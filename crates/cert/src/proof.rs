//! Kernel proof terms built from a certificate's monotone skeleton.
//!
//! [`kernel_proof`] translates a [`Certificate`] into kernel terms and asks
//! the kernel to check every rule application:
//!
//! * every assumption is pushed into one [`Ctx`], in certificate order, so the
//!   node citing assumption `i` is `Var(assumptions.len() - 1 - i)`;
//! * a rule node becomes `Const(rule)` applied first to the parameter values
//!   from its bindings (in the rule's parameter order) and then to the proof
//!   terms of its premises (in the rule's premise order). A disjunctive
//!   premise's proof is the selected branch wrapped in its nested sum
//!   injection; an existential premise's proof is a `pair` of its closed
//!   witness and the body proof;
//! * an interpretation application becomes `Const(interpretation)` applied to
//!   the proof term of its premise; the kernel's declaration type is
//!   `from → to`, and the node's conclusion must be the declared `to`;
//! * an axiom instance becomes `Const(axiom)` applied to the recorded binder
//!   values (in the declaration's binder order). The kernel's declaration type
//!   is the universal proposition, so the term's type is the substituted
//!   conclusion, and the kernel checks every value against its binder domain;
//! * a [`Node::Gap`] has no proof term and cannot be a premise. A gap may be
//!   the root; the report then has `root_proved = false`.
//!
//! The check is deliberately monotone: `unless` conditions and guards are not
//! part of the kernel type of a rule and are not inspected here. A certificate
//! whose blocker is already proved still has a well-typed monotone proof term.
//! The defeater conditions are a separate layer; this function must not be read
//! as establishing the legal conclusion.
//!
//! Structural errors (unknown rules, missing or extra bindings, out-of-range
//! or forward premise references, gaps used as premises, bad assumption
//! indices) are reported with the node they belong to. The kernel remains the
//! authority on types: a step is successful only when `check` accepts its
//! term at the node's conclusion.

use std::collections::BTreeMap;
use std::fmt;

use std_deduce_kernel::conv::convertible;
use std_deduce_kernel::env::{DeclKind, PremiseKind};
use std_deduce_kernel::term::is_closed;
use std_deduce_kernel::{check as kernel_check, Ctx, Env, Expr};

use crate::model::{Certificate, Node, NodeId, PremiseChoice};

/// A successful kernel check of a certificate's monotone skeleton.
#[derive(Debug, Clone, PartialEq)]
pub struct KernelProofReport {
    /// The kernel term for the root node. `None` when the certificate has no
    /// root or the root is a [`Node::Gap`].
    pub root_term: Option<Expr>,
    /// Whether the root was accepted by the kernel. False for a gap or a
    /// missing root; no proof is invented for either.
    pub root_proved: bool,
    /// Every rule application, in node order. A step whose check failed is
    /// returned as an error instead, so every entry here passed.
    pub steps: Vec<KernelStep>,
}

/// One rule application that passed the kernel check.
#[derive(Debug, Clone, PartialEq)]
pub struct KernelStep {
    /// The rule application node this term belongs to.
    pub node: NodeId,
    /// The rule constant the term is headed by.
    pub rule: String,
    /// `Const(rule)` applied to the parameter values and premise proofs.
    pub term: Expr,
    /// Whether the kernel accepted `term` at the node's conclusion. A
    /// rejection is returned as a [`KernelProofError`], so entries in a
    /// returned report are always `true`.
    pub checked: bool,
}

/// A certificate cannot be turned into a kernel-checked proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelProofError {
    /// The offending node, when the failure belongs to one.
    pub node: Option<NodeId>,
    /// The failed criterion, including the values involved.
    pub message: String,
}

impl KernelProofError {
    fn at(node: NodeId, message: impl Into<String>) -> Self {
        KernelProofError {
            node: Some(node),
            message: message.into(),
        }
    }
}

impl fmt::Display for KernelProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.node {
            Some(node) => write!(f, "节点 {node}：{}", self.message),
            None => f.write_str(&self.message),
        }
    }
}

impl std::error::Error for KernelProofError {}

/// Build the kernel proof term behind a certificate and check every step.
///
/// The assumptions form the local context; rule nodes are rebuilt from their
/// bindings and cited premises. A [`Node::Gap`] contributes no term. See the
/// module documentation for the translation and for what is deliberately out
/// of scope (`unless`).
pub fn kernel_proof(env: &Env, cert: &Certificate) -> Result<KernelProofReport, KernelProofError> {
    if let Some(root) = cert.root {
        if root >= cert.nodes.len() {
            return Err(KernelProofError::at(
                root,
                format!("根节点索引越界：证书只有 {} 个节点", cert.nodes.len()),
            ));
        }
    }

    // Every assumption is a hypothesis of the same derivation, so they share
    // one context in certificate order. Each hypothesis must itself be a
    // proposition: a context entry that is not a type would make the proof
    // meaningless even if the kernel never happened to inspect it.
    let mut ctx = Ctx::new();
    for (index, assumption) in cert.assumptions.iter().enumerate() {
        let proposition = Expr::from(&assumption.proposition);
        kernel_check::check(env, &Ctx::new(), &proposition, &Expr::Sort(0)).map_err(|error| {
            let node = cert.nodes.iter().position(
                |node| matches!(node, Node::Assumption { assumption } if *assumption == index),
            );
            KernelProofError {
                node,
                message: format!("假设 {index} 不是命题：{error}"),
            }
        })?;
        ctx.push(None, proposition);
    }

    let mut proofs: Vec<Option<Expr>> = vec![None; cert.nodes.len()];
    let mut steps = Vec::new();

    for (id, node) in cert.nodes.iter().enumerate() {
        match node {
            Node::Assumption { assumption } => {
                if *assumption >= cert.assumptions.len() {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "引用了不存在的假设 {assumption}：证书只有 {} 条假设",
                            cert.assumptions.len()
                        ),
                    ));
                }
                // The last assumption pushed is the innermost binder.
                let index = cert.assumptions.len() - 1 - *assumption;
                proofs[id] = Some(Expr::Var(index));
            }
            Node::RuleApplication {
                rule,
                conclusion,
                premises,
                bindings,
                choices,
                ..
            } => {
                let decl = env
                    .get(rule)
                    .ok_or_else(|| KernelProofError::at(id, format!("未知规则 `{rule}`")))?;
                let DeclKind::Rule(rule_decl) = &decl.kind else {
                    return Err(KernelProofError::at(id, format!("`{rule}` 不是规则")));
                };

                if premises.len() != rule_decl.premises.len() {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "规则 `{rule}` 有 {} 个前提，本步引用了 {} 个节点",
                            rule_decl.premises.len(),
                            premises.len()
                        ),
                    ));
                }

                let mut binding_map: BTreeMap<&str, Expr> = BTreeMap::new();
                for entry in bindings {
                    if !rule_decl
                        .params
                        .iter()
                        .any(|(parameter, _)| parameter.as_ref() == entry.parameter)
                    {
                        return Err(KernelProofError::at(
                            id,
                            format!("绑定参数 `{}` 不是规则 `{rule}` 的参数", entry.parameter),
                        ));
                    }
                    if binding_map.contains_key(entry.parameter.as_str()) {
                        return Err(KernelProofError::at(
                            id,
                            format!("参数 `{}` 被重复绑定", entry.parameter),
                        ));
                    }
                    let value = Expr::from(&entry.value);
                    if !is_closed(&value) {
                        return Err(KernelProofError::at(
                            id,
                            format!("参数 `{}` 的绑定值不是闭合项", entry.parameter),
                        ));
                    }
                    binding_map.insert(entry.parameter.as_str(), value);
                }

                let mut arguments =
                    Vec::with_capacity(rule_decl.params.len() + rule_decl.premises.len());
                let values: Vec<(std_deduce_kernel::Name, Expr)> = rule_decl                    .params
                    .iter()
                    .map(|(parameter, _)| {
                        binding_map
                            .get(parameter.as_ref())
                            .map(|value| (parameter.clone(), value.clone()))
                            .ok_or_else(|| {
                                KernelProofError::at(
                                    id,
                                    format!(
                                        "参数 `{parameter}` 没有绑定；本步不是规则 `{rule}` 的完整实例"
                                    ),
                                )
                            })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                arguments.extend(values.iter().map(|(_, value)| value.clone()));
                let selections = resolve_step_choices(id, rule, rule_decl, choices)?;

                for (index, premise) in premises.iter().enumerate() {
                    if *premise >= cert.nodes.len() {
                        return Err(KernelProofError::at(
                            id,
                            format!(
                                "前提节点索引 {premise} 越界：证书只有 {} 个节点",
                                cert.nodes.len()
                            ),
                        ));
                    }
                    if *premise >= id {
                        return Err(KernelProofError::at(
                            id,
                            format!("前提节点 {premise} 必须是当前节点之前的节点"),
                        ));
                    }
                    let proof = proofs[*premise].as_ref().ok_or_else(|| {
                        let reason = if matches!(&cert.nodes[*premise], Node::Gap { .. }) {
                            "是未闭合的缺口，不能充当前提"
                        } else {
                            "没有可用的证明项"
                        };
                        KernelProofError::at(id, format!("前提 {premise} {reason}"))
                    })?;
                    let argument = match (&rule_decl.premises[index].kind, &selections[index]) {
                        (PremiseKind::Plain(_), StepChoice::Plain) => proof.clone(),
                        (PremiseKind::Or(branches), StepChoice::Branch { branch }) => {
                            // The nested sum is right-leaning and its last
                            // level joins the last two branches directly, so
                            // the final branch carries the proof under a bare
                            // `inr` chain, while every earlier branch ends in
                            // `inl`. The cited node proves the selected
                            // branch; the injection is what places that proof
                            // in the premise's sum type.
                            let mut term = if *branch + 1 == branches.len() {
                                proof.clone()
                            } else {
                                Expr::inl(proof.clone())
                            };
                            for _ in 0..*branch {
                                term = Expr::inr(term);
                            }
                            term
                        }
                        (PremiseKind::Exists { .. }, StepChoice::Witness { witness }) => {
                            // The dependent pair carries the closed witness in
                            // its first component and the body proof in its
                            // second; the kernel checks the witness against
                            // the domain and the proof against the body
                            // instantiated with that witness.
                            Expr::pair(witness.clone(), proof.clone())
                        }
                        _ => {
                            return Err(KernelProofError::at(
                                id,
                                format!(
                                    "规则 `{rule}` 的第 {} 个前提的选择与声明不一致",
                                    index + 1
                                ),
                            ));
                        }
                    };
                    arguments.push(argument);
                }

                let term = Expr::apps(Expr::constant(rule), arguments);
                let conclusion_expr = Expr::from(conclusion);
                // The claimed conclusion is a proposition in its own right,
                // not just a type that happens to match in the assumption
                // context. Otherwise an open expression could hide behind a
                // well-typed step.
                kernel_check::check(env, &Ctx::new(), &conclusion_expr, &Expr::Sort(0))
                    .map_err(|error| KernelProofError::at(id, format!("结论不是命题：{error}")))?;
                kernel_check::check(env, &ctx, &term, &conclusion_expr).map_err(|error| {
                    KernelProofError::at(
                        id,
                        format!("规则 `{rule}` 的证明项未通过内核检查：{error}"),
                    )
                })?;

                steps.push(KernelStep {
                    node: id,
                    rule: rule.clone(),
                    term: term.clone(),
                    checked: true,
                });
                proofs[id] = Some(term);
            }
            Node::AxiomInstance {
                axiom,
                bindings,
                conclusion,
                ..
            } => {
                let decl = env
                    .get(axiom)
                    .ok_or_else(|| KernelProofError::at(id, format!("未知全称公理 `{axiom}`")))?;
                let DeclKind::Fact { .. } = &decl.kind else {
                    return Err(KernelProofError::at(
                        id,
                        format!("`{axiom}` 不是断言命题的事实声明，不能作为公理实例化的依据"),
                    ));
                };
                let Some((variables, _)) = std_deduce_kernel::env::named_binders(env, &decl.ty)
                    .map_err(|error| {
                        KernelProofError::at(
                            id,
                            format!("无法解析全称公理 `{axiom}` 的类型：{error}"),
                        )
                    })?
                else {
                    return Err(KernelProofError::at(
                        id,
                        format!("`{axiom}` 的类型不是带命名绑定变量的全称命题"),
                    ));
                };
                if bindings.len() != variables.len() {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "全称公理 `{axiom}` 有 {} 个绑定变量，本步记录了 {} 个绑定",
                            variables.len(),
                            bindings.len()
                        ),
                    ));
                }
                let mut values = Vec::with_capacity(variables.len());
                for (index, (variable, binding)) in
                    variables.iter().zip(bindings.iter()).enumerate()
                {
                    if variable.as_ref() != binding.parameter.as_str() {
                        return Err(KernelProofError::at(
                            id,
                            format!(
                                "全称公理 `{axiom}` 的第 {} 个绑定变量是 `{variable}`，\
                                 本步记录的是 `{}`",
                                index + 1,
                                binding.parameter
                            ),
                        ));
                    }
                    let value = Expr::from(&binding.value);
                    if !is_closed(&value) {
                        return Err(KernelProofError::at(
                            id,
                            format!("绑定变量 `{variable}` 的取值不是闭合项"),
                        ));
                    }
                    values.push(value);
                }
                // `Const(axiom)` applied to the binder values: the kernel's
                // declaration type is the universal proposition, so the term
                // has the substituted body as its type. The kernel checks every
                // value against its binder domain.
                let term = Expr::apps(Expr::constant(axiom), values);
                let conclusion_expr = Expr::from(conclusion);
                kernel_check::check(env, &Ctx::new(), &conclusion_expr, &Expr::Sort(0))
                    .map_err(|error| KernelProofError::at(id, format!("结论不是命题：{error}")))?;
                kernel_check::check(env, &ctx, &term, &conclusion_expr).map_err(|error| {
                    KernelProofError::at(
                        id,
                        format!("全称公理 `{axiom}` 的实例项未通过内核检查：{error}"),
                    )
                })?;
                steps.push(KernelStep {
                    node: id,
                    rule: axiom.clone(),
                    term: term.clone(),
                    checked: true,
                });
                proofs[id] = Some(term);
            }
            Node::InterpretationApplication {
                interpretation,
                premise,
                conclusion,
            } => {
                let Some(entry) = cert.interpretations.get(*interpretation) else {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "引用了不存在的解释 {interpretation}：证书只有 {} 条解释",
                            cert.interpretations.len()
                        ),
                    ));
                };
                let decl = env
                    .get(&entry.id)
                    .ok_or_else(|| KernelProofError::at(id, format!("未知解释 `{}`", entry.id)))?;
                let DeclKind::Interpretation(declared) = &decl.kind else {
                    return Err(KernelProofError::at(id, format!("`{}` 不是解释", entry.id)));
                };
                if *premise >= cert.nodes.len() {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "前提节点索引 {premise} 越界：证书只有 {} 个节点",
                            cert.nodes.len()
                        ),
                    ));
                }
                if *premise >= id {
                    return Err(KernelProofError::at(
                        id,
                        format!("前提节点 {premise} 必须是当前节点之前的节点"),
                    ));
                }
                let proof = proofs[*premise].as_ref().ok_or_else(|| {
                    let reason = if matches!(&cert.nodes[*premise], Node::Gap { .. }) {
                        "是未闭合的缺口，不能充当前提"
                    } else {
                        "没有可用的证明项"
                    };
                    KernelProofError::at(id, format!("前提 {premise} {reason}"))
                })?;
                // `Const(interpretation)` applied to the premise proof: the
                // kernel's declaration type is `from → to`, so the term's type
                // is the declaration's `to`. The certificate's conclusion must
                // be that `to`, not merely a proposition.
                let term = Expr::apps(Expr::constant(&entry.id), [proof.clone()]);
                let conclusion_expr = Expr::from(conclusion);
                let same_to = convertible(env, &Ctx::new(), &conclusion_expr, &declared.to)
                    .map_err(|error| {
                        KernelProofError::at(id, format!("无法判定解释结论与声明是否等价：{error}"))
                    })?;
                if !same_to {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "解释 `{}` 的结论应当是 `{}`，本步写的是 `{}`",
                            entry.id,
                            std_deduce_kernel::pretty::print_expr(&declared.to),
                            std_deduce_kernel::pretty::print_expr(&conclusion_expr)
                        ),
                    ));
                }
                kernel_check::check(env, &Ctx::new(), &conclusion_expr, &Expr::Sort(0))
                    .map_err(|error| KernelProofError::at(id, format!("结论不是命题：{error}")))?;
                kernel_check::check(env, &ctx, &term, &conclusion_expr).map_err(|error| {
                    KernelProofError::at(
                        id,
                        format!("解释 `{}` 的证明项未通过内核检查：{error}", entry.id),
                    )
                })?;
                proofs[id] = Some(term);
            }
            Node::Gap { .. } => {}
        }
    }

    let root_term = match cert.root {
        None => None,
        Some(root) => match &cert.nodes[root] {
            Node::Gap { .. } => None,
            Node::Assumption { assumption } => {
                let entry = cert.assumptions.get(*assumption).ok_or_else(|| {
                    KernelProofError::at(
                        root,
                        format!(
                            "引用了不存在的假设 {assumption}：证书只有 {} 条假设",
                            cert.assumptions.len()
                        ),
                    )
                })?;
                let term = proofs[root]
                    .clone()
                    .ok_or_else(|| KernelProofError::at(root, "假设节点没有可用的证明项"))?;
                let proposition = Expr::from(&entry.proposition);
                kernel_check::check(env, &ctx, &term, &proposition).map_err(|error| {
                    KernelProofError::at(root, format!("根节点的假设证明项未通过内核检查：{error}"))
                })?;
                Some(term)
            }
            Node::RuleApplication { .. }
            | Node::InterpretationApplication { .. }
            | Node::AxiomInstance { .. } => Some(
                proofs[root]
                    .clone()
                    .ok_or_else(|| KernelProofError::at(root, "推导节点没有可用的证明项"))?,
            ),
        },
    };

    Ok(KernelProofReport {
        root_proved: root_term.is_some(),
        root_term,
        steps,
    })
}

/// Which branch or witness one compound premise of a step used, as read from
/// the certificate's `choices` array.
enum StepChoice {
    Plain,
    /// The selected zero-based branch of a disjunctive premise.
    Branch {
        branch: usize,
    },
    /// The closed witness of an existential premise.
    Witness {
        witness: Expr,
    },
}

/// Structural resolution of a step's choices before building the kernel term.
///
/// The logical checker validates the same records in detail; this pass only
/// needs to know which branch/witness to build, and refuses mismatched or
/// missing selections so the kernel layer is never handed a guessed choice.
fn resolve_step_choices(
    id: NodeId,
    rule: &str,
    declared: &std_deduce_kernel::RuleDecl,
    choices: &[PremiseChoice],
) -> Result<Vec<StepChoice>, KernelProofError> {
    let mut selected: Vec<StepChoice> = (0..declared.premises.len())
        .map(|_| StepChoice::Plain)
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    for choice in choices {
        let index = match choice {
            PremiseChoice::Branch { premise, .. } => *premise,
            PremiseChoice::Witness { premise, .. } => *premise,
        };
        if index >= declared.premises.len() {
            return Err(KernelProofError::at(
                id,
                format!(
                    "规则 `{rule}` 只有 {} 个前提，选择记录了不存在的第 {} 个前提",
                    declared.premises.len(),
                    index + 1
                ),
            ));
        }
        if !seen.insert(index) {
            return Err(KernelProofError::at(
                id,
                format!("规则 `{rule}` 的第 {} 个前提被多次选择", index + 1),
            ));
        }
        selected[index] = match (&declared.premises[index].kind, choice) {
            (PremiseKind::Plain(_), _) => {
                return Err(KernelProofError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的第 {} 个前提是普通命题，不能记录选择",
                        index + 1
                    ),
                ));
            }
            (PremiseKind::Or(branches), PremiseChoice::Branch { branch, .. }) => {
                if *branch >= branches.len() {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的第 {} 个前提只有 {} 个分支，选择指向第 {} 个",
                            index + 1,
                            branches.len(),
                            branch + 1
                        ),
                    ));
                }
                StepChoice::Branch { branch: *branch }
            }
            (PremiseKind::Or(_), PremiseChoice::Witness { .. }) => {
                return Err(KernelProofError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的第 {} 个前提是析取，不能记录见证",
                        index + 1
                    ),
                ));
            }
            (PremiseKind::Exists { .. }, PremiseChoice::Witness { witness, .. }) => {
                let witness = Expr::from(witness);
                if !is_closed(&witness) {
                    return Err(KernelProofError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的第 {} 个前提的存在见证不是闭合项",
                            index + 1
                        ),
                    ));
                }
                StepChoice::Witness { witness }
            }
            (PremiseKind::Exists { .. }, PremiseChoice::Branch { .. }) => {
                return Err(KernelProofError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的第 {} 个前提是存在量词，不能记录分支",
                        index + 1
                    ),
                ));
            }
        };
    }
    for (index, premise) in declared.premises.iter().enumerate() {
        if matches!(
            premise.kind,
            PremiseKind::Or(_) | PremiseKind::Exists { .. }
        ) && !seen.contains(&index)
        {
            return Err(KernelProofError::at(
                id,
                format!(
                    "规则 `{rule}` 的第 {} 个前提是复合前提，本步没有记录选择",
                    index + 1
                ),
            ));
        }
    }
    Ok(selected)
}
