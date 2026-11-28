//! Independent checking of certificates against an environment.
//!
//! [`check`] rebuilds every rule application from the rule declaration, the
//! recorded parameter bindings and the cited premise nodes. It depends on the
//! kernel only: it does not use the reasoner, its search state or its
//! derivation type.
//!
//! ## What is checked
//!
//! * Every assumption node cites an existing assumption whose proposition is
//!   a proposition. Every listed assumption carries the identity of the fact
//!   it records: a disputed proposition is not an assumption, and one
//!   proposition cannot appear under two identities, because conflict
//!   resolution reads that identity as evidence. Those comparisons use kernel
//!   conversion, so alpha- and eta-variants count as the same proposition. The
//!   recorded identity must also agree with the loaded environment: when the
//!   environment registers the same proposition as a fact, the certificate
//!   must write the same identity, and a strict identity (`verified` /
//!   `stipulated`) must be backed by such a registration. A non-strict identity
//!   with no loaded fact is a session fact (`:given`), whose truth the checker
//!   cannot verify; only its consistency with the certificate's resolution is
//!   checked.
//! * Every rule application names a rule, cites exactly as many premises as
//!   the rule has and cites them in the rule's own order, and cites only
//!   earlier nodes.
//! * Every axiom instance names an environment `Fact` declaration whose
//!   declared type is a telescope of named universal binders ending in a
//!   proposition, and whose identity the certificate records verbatim (a
//!   `disputed` fact is not a source). It binds every binder exactly once, in
//!   the declaration's order, to a closed value; the kernel checks each value
//!   against the instantiated binder domain. The conclusion must be exactly the
//!   declaration's body with those values substituted, compared by kernel
//!   conversion, and must be closed: a free variable, a bound-variable capture
//!   or a leaked binder variable is rejected. The node has no premise; the
//!   universal declaration is its evidence, and its recorded identity is
//!   compared with the environment's registration. Its recorded `sources` are
//!   the declaration's provenance: the count, order and every field (text,
//!   locator, version, effective date, note, quote, link, jurisdiction,
//!   retrieval time and hash) must equal the environment's `sources`; an added
//!   or dropped citation is rejected, so a certificate cannot claim a
//!   different article for the universal fact than the ledger declares.
//! * The `alternatives` witness table is checked against the proof nodes: each
//!   listed witness must be a rule application or universal instance that
//!   concludes the group's proposition under kernel conversion; a group is not
//!   empty, does not repeat a node, and does not list the same rule (or the
//!   same universal fact) with the same binding values twice, because that is
//!   one argument, not two. Binding values are compared under kernel
//!   conversion by parameter name, so JSON binding order does not change the
//!   identity and η-equivalent function values remain the same binding. Group
//!   propositions are de-duplicated and matched against the root the same way,
//!   so an η-variant cannot bypass the root membership check. A group marked as
//!   truncated must record exactly the per-conclusion bound; a group not marked
//!   truncated must stay within the bound. The root, when it is a derivation
//!   step, must appear among the witnesses of its own conclusion. Every
//!   derivation step must appear in the witness group of its own conclusion; a
//!   group marked `truncated` is the only allowed omission, and the check stays
//!   inside the certificate instead of re-searching the environment.
//! * The bindings name only rule parameters, bind each parameter exactly once
//!   and are closed terms.
//! * Instantiating the rule's premises with those bindings yields exactly the
//!   propositions of the cited nodes; instantiating the conclusion yields
//!   exactly the node's conclusion.
//! * Every interpretation application cites an entry of the interpretations
//!   table and an earlier node proving the declared `from`, and concludes the
//!   declared `to`. A node whose conclusion was interpretation-derived may not
//!   be a rule premise or another interpretation's premise: rules never consume
//!   an interpretation conclusion, and interpretations never chain.
//! * Every rule application's applicability record is recomputed from the
//!   rule's loaded declaration and the occurrence records the environment
//!   registers for each cited premise proposition (a derived premise does not
//!   change the input), with the session values read from the certificate's
//!   environment identity. The verdict, reference dates/places, rule scope,
//!   session fallback and reason must match field by field; a rule step whose
//!   recomputed verdict is `inapplicable` or `undecidable` is rejected. A gap
//!   candidate's record is recomputed from its bindings and held premises:
//!   they must partition the rule's instantiated premises in order, the
//!   instantiated conclusion must equal the gap proposition, and the anchor is
//!   rebuilt from the held propositions' environment occurrences.
//! * No instantiated `unless` condition is proved anywhere in the
//!   certificate, and none holds as a proposition asserted by an environment
//!   axiom. The check is against all proved propositions, not only the ones
//!   reached from the root: a blocker proved in another branch, or declared
//!   by an `axiom` whose declared type is a proposition, retracts the step
//!   too. Every assumption in the certificate's table counts, whether or not
//!   a node cites it, and must itself be a proposition. Propositions are
//!   compared by kernel definitional equality, so alpha- and eta-variants of
//!   a proved blocker retract the step as well.
//! * No instantiated `unless` condition is derivable from the environment's
//!   rules when the certificate merely omits its derivation. The checker
//!   computes a conservative fixed-point superset of the propositions the
//!   environment's rules can derive, ignoring `unless`, conflicts and
//!   priorities. The superset has two layers. Ground facts are the
//!   conclusions of the statically evaluable rules. Conclusion patterns come
//!   from rules that cannot be evaluated statically (for example one that
//!   references a premise binder), and propagate through every rule premise
//!   until a fixed point. A blocker in that superset but not among the proved
//!   propositions rejects the step: a fact match says the environment can
//!   derive the blocker without the certificate showing the derivation, a
//!   pattern match says the blocker cannot be confirmed clear. Both
//!   comparisons use kernel conversion, and pattern matching is followed by
//!   conversion too, so alpha- and eta-variants match. The closure is
//!   computed only when a rule step that Pass 2 rebuilds has an `unless`. A
//!   blocker with no extractable predicate head is rejected as well.
//!   Exceeding the closure's bounds is an error, never a pass.
//! * A rule whose opened premises, conclusion or `unless` conditions mention a
//!   premise binder (`premise h : ...` referenced as `?h`) is rejected:
//!   dependent premises are not supported, and a checker that left `?h`
//!   uninstantiated would silently miss the condition.
//! * Every conflict's two propositions must be propositions, and every
//!   conflict resolution is validated against the declared priorities: the
//!   basis must be a strict fact (`verified` or `stipulated`) or the
//!   environment's effective priority edges, an unusable priority must record
//!   exactly the declared edges between the sides, and an unresolved reason
//!   must match the provenances, the recorded identities and the graph. A
//!   fact-based defeat requires a strict winner and a non-strict loser; an
//!   unresolved conflict between two facts requires both to be strict or both
//!   to be claims; the non-strict-fact reason requires one claim side and one
//!   rule side, with the table recording the stated identity. The provenances
//!   themselves are checked first: a rule witness must be a rule of the
//!   environment that no other witness on the same side repeats, its
//!   conclusion head must agree with the conflict proposition when both heads
//!   are concrete, and an assumption side's proposition must occur in the
//!   certificate's assumption table. See "Root and conflicts" below.
//! * A conflict the certificate does **not** record is not invisible: every
//!   conclusion the root reaches is compared with every environment fact that
//!   seeds a derivation, with the same conflict judgement the reasoner uses, and
//!   the omitted conflict fails the check. See "Conflicts the certificate
//!   omits" below for the scope and the resolution matrix.
//!
//! The derivability superset is not a second reasoner and does not claim the
//! reasoner's exact semantics; it is deliberately larger. It may therefore
//! reject a step whose blocker has a counter-argument elsewhere in the
//! environment. That is the intended direction: refuse a false green rather
//! than certify an omitted blocker.
//!
//! Open obligations that can be recomputed are matched one-to-one against the
//! certificate's nodes and recorded conflicts: each gap node carries a
//! `missing_premise` obligation `gap-{node}`, each unresolved conflict carries
//! an `unresolved_conflict` obligation `conflict-{index}`, and the
//! case-local-extension marker is the only accepted `needs_human_determination`
//! id, whose listed nodes must be rule applications. A `missing_source` or
//! `other` obligation, or any other `needs_human_determination` id, cannot be
//! recomputed and is refused. The `open_concept` obligation is derived data
//! rather than a note. It is recomputed from the environment's `open` markers
//! and the proof graph reachable from the root ([`crate::open::dependency`]),
//! and a certificate that records a different one — or none, or several — is
//! rejected. A rule step
//! concluding an open concept (`重大`, `情节严重`), a universal instance of it or
//! a root that is such a predicate depends on a human judgement; the certificate
//! must not report it as unconditional. An `interpretation_application` that
//! licenses the concept releases the obligation instead, because the sourced
//! interpretation is itself the explicit human reading; the same recomputation
//! decides both directions, so the builder and the checker cannot disagree.
//!
//! A [`Node::Gap`] proves nothing, so it cannot be a premise. It may be the
//! root; the report then says `root_proved = false`.
//!
//! ## Root and conflicts
//!
//! `root_proved` means the root has a legal proof *under the assumptions the
//! certificate lists*; it is not an unconditional legal conclusion. A root
//! that is itself an assumption is still proved, but the report says so
//! (`root_is_assumption`) and gives the condition count (`assumption_count`).
//!
//! If the root proposition occurs in a recorded conflict, the check rejects a
//! root on the losing side. An unresolved conflict normally rejects the root
//! too; the exception is `conflicting_assumptions` (two facts, both strict or
//! both claims), which records an honest factual standoff: the check passes,
//! the report sets `root_conflict_unresolved`, and a renderer must not call
//! the root a proved conclusion (the CLI says the root is an undecided strict
//! fact / fact and exits `1` for the unresolved conflict). A root on the
//! winning side is accepted and the report sets `conflict_resolved`.
//!
//! Every recorded conflict resolution is validated against the environment's
//! declared priorities, not just the root's. Both conflict propositions must be
//! propositions, checked the same way as node propositions. Before the
//! resolution is read, each side's provenance is checked: a rule witness must
//! be an environment rule that no other witness on the same side repeats and
//! whose conclusion head agrees with the conflict proposition when both heads
//! are concrete; an assumption side's proposition must occur in the
//! certificate's assumption table. The checker rebuilds the priority graph from
//! the kernel declarations (top-level `priority` declarations plus rule-internal
//! `defeated_by` / `prefer` clauses of one package) and computes its strongly
//! connected components, so an edge on a cycle is known to be unusable. A
//! priority-based defeat must cite, for every winning-side x losing-side rule
//! pair, at least one edge that the environment really declares, with the same
//! direction, declaring module or rule, clause and sources in the same order;
//! every cited edge must be effective (not on a cycle); and the checker
//! recomputes that the winning side covers every pair and the losing side does
//! not. An unusable priority must list at least one and exactly the
//! environment's declared edges between the two sides (both directions, all
//! sources), and no side may fully cover the other. An assumption-based defeat
//! must name a strict fact as the winner; the loser may be a rule conclusion or
//! a claim, never another strict fact. An unresolved reason must match the
//! provenances and the recorded identities: two facts that are both strict or
//! both claims, a lost witness list with no assumption side, no declared edge
//! at all, or exactly the declared but unusable edges. A claim against a rule
//! conclusion is recorded as `non_strict_fact` with the claim's identity. The
//! report's
//! `priority_sources_checked` says the edges recorded by the certificate
//! passed; it does not mean every priority in the environment was inspected,
//! and an order no conflict cites is never compared.
//!
//! ## Conflicts the certificate omits
//!
//! The recorded conflicts above are only half the layer: a certificate is
//! user-supplied, so a missing record must not be invisible. Every conclusion
//! the root reaches — a rule application, an interpretation application, a
//! universal instance, and an assumption when the root is one — is compared
//! with every environment fact that seeds a derivation, through the same
//! [`crate::conflict::in_conflict`] judgement the reasoner records conflicts
//! with. The environment facts are `verified`, `stipulated`, `user_asserted`
//! and `assumed`; a `disputed` fact asserts what the other side claims and
//! takes part in no derivation. A conflict found this way must already be
//! recorded with the resolution the conflict model gives it:
//!
//! * a strict fact wins against a rule conclusion, an interpretation
//!   conclusion, a universal instance and a claim;
//! * two strict facts have no order: a conclusion that is itself a strict
//!   fact must record the standoff as `conflicting_assumptions`, and the check
//!   accepts the recorded unresolved conflict; the CLI's unresolved count
//!   keeps the run at exit `1`;
//! * a claim never wins: facing a conclusion it is `non_strict_fact`, facing
//!   another fact it is `conflicting_assumptions`.
//!
//! A missing record, or a recorded resolution contrary to that matrix, fails
//! the check with the node, the opposing proposition and its identity named.
//! A fact a recorded conflict already removed from the fact base is not
//! compared again: removals only accumulate, so the derivation itself has set
//! that fact aside. The scan is bounded by `MAX_CONFLICT_COMPARISONS`; over
//! the bound is an error, never a partial check.
//!
//! ## Calling preconditions
//!
//! `check` takes the loaded environment and the certificate as separate
//! values. It validates the certificate's nodes, assumptions, interpretations,
//! conflicts and applicability records against that environment, but it does
//! **not** compare
//! [`Certificate::environment`](crate::Certificate::environment) with the
//! environment it was handed: the certificate's recorded identity is not
//! derived from `env`, and the caller must compare it first
//! ([`EnvironmentIdentity::differences`](crate::EnvironmentIdentity::differences)).
//! The CLI's `:verify-cert` does exactly that before calling this function, so
//! a library user that skips the identity comparison still gets the node
//! checks but not the guarantee that the certificate belongs to this
//! environment (profile, packs, corpora, `as_of`, jurisdiction).
//!
//! ## What is not checked here
//!
//! Conflicts between two conclusions with no environment fact involved — for
//! example two rule conclusions contradicting each other — are not
//! reconstructed: only a recorded one is validated. Citations are compared as
//! data, and their legal effect is not judged. The certificate's `metadata`
//! (`generated_at`, `tool`, `tool_version`), an assumption's `label` and a
//! gap's `note` are display metadata: they are never compared against the
//! environment or the proof graph, and editing them does not fail the check.
//! The `open_concept`, `missing_premise` and `unresolved_conflict` obligations
//! are recomputed, and the case-local-extension `needs_human_determination`
//! obligation is checked against its listed rule-application nodes; a
//! `missing_source` or `other` obligation, or any other
//! `needs_human_determination` id, cannot be recomputed and is refused.
//! Whether the root is proved depends only on the
//! conflicts the root takes part in; a conflict elsewhere is validated but does
//! not change `root_proved`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use std_deduce_kernel::conv::convertible;
use std_deduce_kernel::env::{
    escape_control, named_binders, substitute_pattern_constants, DeclKind, OpenPremise,
    PremiseKind, RuleDecl,
};
use std_deduce_kernel::norm::{evaluate_arithmetic, normalize};
use std_deduce_kernel::pretty::print_expr;
use std_deduce_kernel::term::{instantiate_telescope, is_closed};
use std_deduce_kernel::{check as kernel_check, Ctx, Env, Expr};

use crate::applicability::{
    ApplicabilityAnchor, ApplicabilityReasonKind, DatedEvidence, PlaceEvidence, RuleApplicability,
    ScopeEvidence, SessionEvidence,
};
use crate::closure;
use crate::conflict::{in_conflict, view as conflict_view, ConflictView, Declarations};
use crate::environment::EnvironmentIdentity;
use crate::expr::CertExpr;
use crate::key::expression_key;
use crate::model::{
    Certificate, Conflict, Explicit, FactIdentity, GuardRecord, InterpretationDirection,
    IssueAsOfSource, Node, NodeId, ObligationKind, OpenObligation, PremiseChoice, PriorityClause,
    PriorityEdge, PriorityOrigin, Provenance, Resolution, ResolutionBasis, Side, UnresolvedReason,
    MAX_CERT_WITNESSES_PER_CONCLUSION,
};
use crate::source::Source;

/// The result of a successful certificate check.
///
/// The report does not claim that the root is an unconditional legal
/// conclusion. `root_proved` means the root has a legal proof *under the
/// assumptions the certificate lists*; `assumption_count` and
/// `root_is_assumption` make that conditionality visible.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckReport {
    /// Whether the root node has a legal proof under the certificate's
    /// assumptions. False when the root is a gap or when the certificate has
    /// no root. A root that is an assumption is still proved: the proof is the
    /// assumption itself, and `root_is_assumption` reports that.
    pub root_proved: bool,
    /// Whether the root node is an assumption node, i.e. the conclusion is
    /// assumed rather than derived by a rule.
    pub root_is_assumption: bool,
    /// The number of assumptions in the certificate's assumption table.
    /// `root_proved` is relative to all of them: every listed assumption is in
    /// scope whether or not a node cites it.
    pub assumption_count: usize,
    /// Whether the root proposition takes part in a recorded conflict and is
    /// on the winning side. The recorded resolution, including its priority
    /// edges, has been validated against the environment.
    pub conflict_resolved: bool,
    /// Whether the root proposition is a side of an accepted unresolved
    /// conflict: the certificate records that two facts (both strict, or both
    /// claims) stand undecided. The check passes because the standoff is
    /// honest, not because the root is settled; `root_proved` still describes
    /// the node, but a renderer must not call this root a proved conclusion.
    /// The CLI exits `1` for the unresolved conflict. False when the root
    /// takes no recorded side, or when its conflict was decided.
    pub root_conflict_unresolved: bool,
    /// Whether the certificate records open obligations, which need a human
    /// decision. They do not make the check fail.
    pub requires_human: bool,
    /// Whether every priority edge recorded by a `Defeated` conflict with a
    /// priority basis was validated against the environment: each one must be
    /// a declaration the environment really makes, in the recorded direction
    /// and with the recorded origin and sources, and must not lie on a
    /// priority cycle. True when the certificate records no such conflict.
    ///
    /// This reports the *recorded* defeats, not every priority of the
    /// environment: an order that no conflict cites is not compared, so a
    /// true value does not mean the whole priority ledger was audited.
    pub priority_sources_checked: bool,
    /// How many priority edges were compared with the environment: every edge
    /// recorded by a priority-based defeat plus every edge recorded by an
    /// unusable priority.
    pub priority_edges_checked: usize,
    /// How many nodes were validated. Every node is checked, not only those
    /// reachable from the root.
    pub nodes_checked: usize,
}

/// A certificate check failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckError {
    /// The offending node, when the failure belongs to one.
    pub node: Option<NodeId>,
    /// The failed criterion, including the values that were compared.
    pub message: String,
}

impl CheckError {
    fn at(node: NodeId, message: impl Into<String>) -> Self {
        CheckError {
            node: Some(node),
            message: message.into(),
        }
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.node {
            Some(node) => write!(f, "节点 {node}：{}", self.message),
            None => f.write_str(&self.message),
        }
    }
}

impl std::error::Error for CheckError {}

/// Check that every node of `cert` is a legal step against `env`.
///
/// This is the only function that decides certificate validity: `:verify-cert`
/// and every consumer that accepts a certificate must use it. It runs the
/// certificate-wide checks too, including the conflict-completeness scan: a
/// root-reachable conclusion that conflicts with a registered environment fact
/// but is not recorded in `conflicts` is an error here.
///
/// For one side of a conflict that is only being displayed, see
/// [`check_display_projection`]; a successful projection check is **not**
/// certificate validity and must never be rendered as one.
///
/// See the module documentation for the checked criteria and the boundaries.
pub fn check(env: &Env, cert: &Certificate) -> Result<CheckReport, CheckError> {
    check_with(env, cert, true)
}

/// Check a **display projection** of a derivation, such as one side of a
/// conflict that `:why` renders as its own tree.
///
/// A projection is not an exported certificate: by construction it holds one
/// side only and carries no certificate-wide `conflicts` array, so the
/// completeness scan (which requires an unrecorded conflict to have been
/// recorded) cannot apply to it. Every node-level and obligation-level check
/// still runs; only the certificate-wide completeness scan is skipped.
///
/// **This result is not certificate validity.** A certificate that fails
/// [`check`] can pass this projection check, because the projection check does
/// not look at conflicts the certificate omitted. Never treat a successful
/// projection as "the derivation passed independent verification": the
/// display path may say the projection itself is consistent, not that the
/// certificate is valid. `:verify-cert`, `:cert` consumers and every validity
/// decision use [`check`].
pub fn check_display_projection(env: &Env, cert: &Certificate) -> Result<CheckReport, CheckError> {
    check_with(env, cert, false)
}

fn check_with(
    env: &Env,
    cert: &Certificate,
    completeness: bool,
) -> Result<CheckReport, CheckError> {
    if let Some(root) = cert.root {
        if root >= cert.nodes.len() {
            return Err(CheckError::at(
                root,
                format!("根节点索引越界：证书只有 {} 个节点", cert.nodes.len()),
            ));
        }
    }

    // The assumption table's identities are evidence: the conflict layer
    // reads them to decide whether a defeat is legal. They are checked before
    // any node, so a forged identity is reported on its own terms. The
    // environment's facts are read once and shared by the identity and
    // provenance checks.
    let facts = environment_facts(env)?;
    validate_assumptions(env, cert, &facts)?;
    // The event time and place a certificate records for an assumption must be
    // the one the environment registers; the applicability check aligns a rule
    // application's reference dates with these entries, so a forged occurrence
    // is caught before the verdict is recomputed.
    validate_assumption_occurrences(env, cert, &facts)?;
    validate_issues(env, cert)?;
    // The applicability anchor is rebuilt exactly as the reasoner builds it:
    // by each referenced premise proposition's key, looked up in the
    // environment's registered occurrences. A premise proved by a derived
    // conclusion is not missing by itself; when its deriving rule declares
    // `carry_occurrence`, the inherited occurrences are rebuilt from the
    // certificate's recorded witnesses. The declared code hierarchy is read
    // from the current environment, so removing a `within` declaration makes
    // the recorded coverage unreproducible.
    let fact_occurrences = fact_occurrence_index(&facts);
    validate_interpretations(env, cert)?;

    // Pass 1: every node that proves something must prove a proposition, and
    // its proposition is collected for the `unless` check. Gaps prove
    // nothing, so they contribute nothing here.
    let mut proved: BTreeMap<String, Expr> = BTreeMap::new();
    for (id, node) in cert.nodes.iter().enumerate() {
        let (what, proposition) = match node {
            Node::Assumption { assumption } => {
                let Some(entry) = cert.assumptions.get(*assumption) else {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "引用了不存在的假设 {assumption}：证书只有 {} 条假设",
                            cert.assumptions.len()
                        ),
                    ));
                };
                ("假设", Expr::from(&entry.proposition))
            }
            Node::RuleApplication { conclusion, .. } => ("结论", Expr::from(conclusion)),
            Node::InterpretationApplication { conclusion, .. } => ("结论", Expr::from(conclusion)),
            Node::AxiomInstance { conclusion, .. } => ("公理实例的结论", Expr::from(conclusion)),
            Node::Gap { .. } => continue,
        };
        kernel_check::check(env, &Ctx::new(), &proposition, &Expr::Sort(0))
            .map_err(|e| CheckError::at(id, format!("{what}不是命题：{e}")))?;
        proved.insert(
            key(env, &proposition).map_err(|m| CheckError::at(id, m))?,
            proposition,
        );
    }

    // Every listed assumption is part of the context the root is proved
    // relative to, whether or not a node cites it. An unused blocker
    // assumption must still retract the step, and an unused assumption must
    // still be a proposition rather than an arbitrary term.
    for (index, entry) in cert.assumptions.iter().enumerate() {
        let proposition = Expr::from(&entry.proposition);
        kernel_check::check(env, &Ctx::new(), &proposition, &Expr::Sort(0)).map_err(|error| {
            CheckError {
                node: None,
                message: format!("第 {} 条假设不是命题：{error}", index + 1),
            }
        })?;
        let fact_key = key(env, &proposition).map_err(|message| CheckError {
            node: None,
            message: format!("第 {} 条假设：{message}", index + 1),
        })?;
        proved.insert(fact_key, proposition);
    }

    // A proposition asserted by an environment fact is known whether or not
    // the certificate carries a node for it. Without this, a trimmed
    // certificate could drop the blocker's own node and pass.
    for (fact_key, proposition) in environment_propositions(env)? {
        proved.insert(fact_key, proposition);
    }

    // The closure is only needed when a rule step that Pass 2 will rebuild
    // actually has an `unless`. Scanning first avoids its cost — and its
    // bounds — for a certificate that never consults a blocker. Unknown
    // rules and non-rule declarations are still rejected by Pass 2 below.
    let needs_closure = cert.nodes.iter().any(|node| node_has_unless(env, node));
    // Ignoring `unless`, conflicts and priorities gives a superset of what the
    // environment may prove. A blocker in that superset but not in `proved`
    // is derivable without the certificate showing the derivation, so the
    // step must not pass.
    let possible = if needs_closure {
        Some(
            closure::possible(env, proved.values()).map_err(|message| CheckError {
                node: None,
                message,
            })?,
        )
    } else {
        None
    };

    // Pass 2: rebuild each rule application from its own evidence.
    //
    // `interpretation_derived[id]` marks a node whose conclusion was licensed
    // by an interpretation, directly or through a premise. The reasoner never
    // produces either a chain (an interpretation reading another's
    // conclusion) or a rule consuming one, so a certificate that does is not a
    // derivation this build accepts, even if every individual step typechecks.
    let mut interpretation_derived = vec![false; cert.nodes.len()];
    for (id, node) in cert.nodes.iter().enumerate() {
        if let Node::InterpretationApplication {
            interpretation,
            premise,
            conclusion,
        } = node
        {
            let Some(entry) = cert.interpretations.get(*interpretation) else {
                return Err(CheckError::at(
                    id,
                    format!(
                        "引用了不存在的解释 {interpretation}：证书只有 {} 条解释",
                        cert.interpretations.len()
                    ),
                ));
            };
            if *premise >= cert.nodes.len() {
                return Err(CheckError::at(
                    id,
                    format!(
                        "前提节点索引 {premise} 越界：证书只有 {} 个节点",
                        cert.nodes.len()
                    ),
                ));
            }
            if *premise >= id {
                return Err(CheckError::at(
                    id,
                    format!("前提 {premise} 必须是当前节点之前的节点"),
                ));
            }
            if interpretation_derived[*premise] {
                return Err(CheckError::at(
                    id,
                    format!(
                        "前提 {premise} 由解释推出，而解释不能消费另一条解释的结论：\
                         禁止解释链，一次只前进一步"
                    ),
                ));
            }
            let Some(proved) = node_prop(cert, &cert.nodes[*premise]) else {
                return Err(CheckError::at(
                    id,
                    format!("前提 {premise} 是缺口，不能充当解释的前提"),
                ));
            };
            let premise_expr = Expr::from(proved);
            let from = Expr::from(&entry.from);
            let same_from =
                convertible(env, &Ctx::new(), &premise_expr, &from).map_err(|error| {
                    CheckError::at(id, format!("无法判定解释的前提是否等价：{error}"))
                })?;
            if !same_from {
                return Err(CheckError::at(
                    id,
                    format!(
                        "解释 `{}` 的 from 是 `{}`，而前提 {premise} 证成的是 `{}`",
                        entry.id,
                        print_expr(&from),
                        print_expr(&premise_expr)
                    ),
                ));
            }
            let conclusion_expr = Expr::from(conclusion);
            let to = Expr::from(&entry.to);
            let same_to =
                convertible(env, &Ctx::new(), &conclusion_expr, &to).map_err(|error| {
                    CheckError::at(id, format!("无法判定解释的结论是否等价：{error}"))
                })?;
            if !same_to {
                return Err(CheckError::at(
                    id,
                    format!(
                        "解释 `{}` 的 to 是 `{}`，而本步的结论是 `{}`",
                        entry.id,
                        print_expr(&to),
                        print_expr(&conclusion_expr)
                    ),
                ));
            }
            interpretation_derived[id] = true;
            continue;
        }
        // Universal elimination. The node claims that a declared universal
        // fact, asserted under a recorded identity, yields the conclusion when
        // its binding variables take the recorded closed values. Every part is
        // recomputed from the kernel declaration: a changed value, a changed
        // conclusion, an open value or a declaration that is not a universal
        // proposition is rejected.
        if let Node::AxiomInstance {
            axiom,
            identity,
            bindings,
            conclusion,
            sources,
        } = node
        {
            let Some(decl) = env.get(axiom) else {
                return Err(CheckError::at(
                    id,
                    format!("未知全称公理 `{axiom}`：当前环境没有这个声明"),
                ));
            };
            let DeclKind::Fact {
                identity: declared_identity,
            } = &decl.kind
            else {
                return Err(CheckError::at(
                    id,
                    format!("`{axiom}` 不是断言命题的事实声明，不能作为公理实例化的依据"),
                ));
            };
            if !declared_identity.seeds_derivation() {
                return Err(CheckError::at(
                    id,
                    format!(
                        "公理 `{axiom}` 登记为「{}」，断言的是对方的主张，不能作为公理实例化的依据",
                        declared_identity.label_zh()
                    ),
                ));
            }
            if std_deduce_kernel::FactIdentity::from(identity) != *declared_identity {
                return Err(CheckError::at(
                    id,
                    format!(
                        "公理 `{axiom}` 在环境中登记为「{}」，而本步记录的是「{}」",
                        declared_identity.label_zh(),
                        identity.label_zh()
                    ),
                ));
            }
            let declaration = format!("公理 `{axiom}`");
            // The recorded sources are the declaration's provenance, not
            // free text: compare every field with the environment's
            // registration, and allow neither an added nor a dropped source.
            compare_sources(&decl.sources, sources, |message| {
                CheckError::at(id, format!("{declaration}：{message}"))
            })?;
            let Some((variables, body)) = named_binders(env, &decl.ty).map_err(|error| {
                CheckError::at(id, format!("无法解析{declaration}的类型：{error}"))
            })?
            else {
                return Err(CheckError::at(
                    id,
                    format!("{declaration}的类型不是带命名绑定变量的全称命题，不能实例化"),
                ));
            };
            if bindings.len() != variables.len() {
                return Err(CheckError::at(
                    id,
                    format!(
                        "{declaration}有 {} 个绑定变量，本步记录了 {} 个绑定",
                        variables.len(),
                        bindings.len()
                    ),
                ));
            }
            let mut values = Vec::with_capacity(variables.len());
            for (index, (variable, binding)) in variables.iter().zip(bindings.iter()).enumerate() {
                if variable.as_ref() != binding.parameter.as_str() {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "{declaration}的第 {} 个绑定变量是 `{variable}`，本步记录的是 `{}`",
                            index + 1,
                            binding.parameter
                        ),
                    ));
                }
                let value = Expr::from(&binding.value);
                if !is_closed(&value) {
                    return Err(CheckError::at(
                        id,
                        format!("绑定变量 `{variable}` 的取值不是闭合项"),
                    ));
                }
                values.push(value);
            }
            // The declared type must itself be a universal proposition: it must
            // type-check as a proposition, and `named_binders` above already
            // required at least one named binder.
            kernel_check::check(env, &Ctx::new(), &decl.ty, &Expr::Sort(0)).map_err(|error| {
                CheckError::at(
                    id,
                    format!("{declaration}的类型不是命题，不能是公理实例化：{error}"),
                )
            })?;
            let expected = instantiate_telescope(&body, &values);
            // Applying the declaration to the values asks the kernel to check
            // every value against the binder's domain and to confirm the
            // substituted body is the instance's type.
            let applied = Expr::apps(Expr::constant(axiom), values.iter().cloned());
            kernel_check::check(env, &Ctx::new(), &applied, &expected).map_err(|error| {
                CheckError::at(
                    id,
                    format!("{declaration}的绑定值不满足其参数类型：{error}"),
                )
            })?;
            if !is_closed(&expected) {
                return Err(CheckError::at(
                    id,
                    format!("{declaration}的实例结论不是闭合命题：绑定不足或发生变量捕获"),
                ));
            }
            let conclusion_expr = Expr::from(conclusion);
            // The conclusion must not carry the declaration's binders as free
            // variables: an open conclusion is not the result of substituting
            // closed values.
            if !is_closed(&conclusion_expr) {
                return Err(CheckError::at(
                    id,
                    format!(
                        "{declaration}的结论「{}」含有自由变量（绑定变量泄漏），不是闭合命题",
                        print_expr(&conclusion_expr)
                    ),
                ));
            }
            let same =
                convertible(env, &Ctx::new(), &expected, &conclusion_expr).map_err(|error| {
                    CheckError::at(id, format!("无法判定公理实例结论是否等价：{error}"))
                })?;
            if !same {
                return Err(CheckError::at(
                    id,
                    format!(
                        "{declaration}按绑定得到的结论是 `{}`，而本步写的是 `{}`",
                        print_expr(&expected),
                        print_expr(&conclusion_expr)
                    ),
                ));
            }
            continue;
        }
        let Node::RuleApplication {
            rule,
            conclusion,
            computed,
            premises,
            bindings,
            guards,
            choices,
            applicability,
            sources,
        } = node
        else {
            continue;
        };

        let decl = env
            .get(rule)
            .ok_or_else(|| CheckError::at(id, format!("未知规则 `{rule}`")))?;
        let DeclKind::Rule(r) = &decl.kind else {
            return Err(CheckError::at(id, format!("`{rule}` 不是规则")));
        };

        // The recorded sources are the rule declaration's provenance, not free
        // text: compare every field with the environment's registration, and
        // allow neither an added nor a dropped source.
        compare_sources(&decl.sources, sources, |message| {
            CheckError::at(id, format!("规则 `{rule}` 的来源（sources）：{message}"))
        })?;

        if premises.len() != r.premises.len() {
            return Err(CheckError::at(
                id,
                format!(
                    "规则 `{rule}` 有 {} 个前提，本步引用了 {} 个节点",
                    r.premises.len(),
                    premises.len()
                ),
            ));
        }
        for premise in premises {
            if *premise >= cert.nodes.len() {
                return Err(CheckError::at(
                    id,
                    format!(
                        "前提节点索引 {premise} 越界：证书只有 {} 个节点",
                        cert.nodes.len()
                    ),
                ));
            }
            if *premise >= id {
                return Err(CheckError::at(
                    id,
                    format!("前提 {premise} 必须是当前节点之前的节点"),
                ));
            }
            if interpretation_derived[*premise] {
                return Err(CheckError::at(
                    id,
                    format!(
                        "前提 {premise} 由解释推出，而规则不消费解释结论：\
                         解释不触发规则，也不能伪装成规则前提"
                    ),
                ));
            }
        }

        // The applicability record is recomputed from the environment's rule
        // declaration and the occurrence records registered for each cited
        // premise proposition. The checker does not trust the recorded
        // verdict, basis or reason: it derives the anchor itself and compares
        // every field. The node that proves a premise does not decide the
        // input; the proposition does, exactly as the reasoner's occurrence
        // index does.
        let session = declared_session(cert, applicability);
        let expected = rule_applicability_expected(
            env,
            cert,
            premises,
            &fact_occurrences,
            rule,
            &decl.scope,
            session,
        )
        .map_err(|message| CheckError::at(id, message))?;
        compare_applicability(id, applicability, &expected)?;
        if !expected.verdict.allows_firing() {
            return Err(CheckError::at(
                id,
                format!(
                    "规则 `{rule}` 的适用性判定为「{}」，该步不应成立：\
                     不适用或无法判定的实例不触发",
                    expected.verdict.keyword()
                ),
            ));
        }

        let mut binding: BTreeMap<&str, Expr> = BTreeMap::new();
        for entry in bindings {
            if !r
                .params
                .iter()
                .any(|(parameter, _)| parameter.as_ref() == entry.parameter)
            {
                return Err(CheckError::at(
                    id,
                    format!("绑定参数 `{}` 不是规则 `{rule}` 的参数", entry.parameter),
                ));
            }
            if binding.contains_key(entry.parameter.as_str()) {
                return Err(CheckError::at(
                    id,
                    format!("参数 `{}` 被重复绑定", entry.parameter),
                ));
            }
            let value = Expr::from(&entry.value);
            if !is_closed(&value) {
                return Err(CheckError::at(
                    id,
                    format!("参数 `{}` 的绑定值不是闭合项", entry.parameter),
                ));
            }
            binding.insert(entry.parameter.as_str(), value);
        }
        for (parameter, _) in &r.params {
            if !binding.contains_key(parameter.as_ref()) {
                return Err(CheckError::at(
                    id,
                    format!("参数 `{parameter}` 没有绑定；本步不是规则 `{rule}` 的完整实例"),
                ));
            }
        }

        // Only parameters are instantiated by `bindings`. A `?name` constant
        // belonging to a premise binder would be left open; comparing it with
        // the cited node would produce a misleading mismatch, and checking it
        // as a blocker would never match, silently letting the step through.
        let premise_binders = premise_binder_names(r);
        if !premise_binders.is_empty() {
            for (i, _) in r.premises.iter().enumerate() {
                let mentions = match &r.open_premise(i) {
                    OpenPremise::Plain(pattern) => {
                        mentioned_premise_binder(pattern, &premise_binders)
                    }
                    OpenPremise::Or(branches) => branches
                        .iter()
                        .find_map(|branch| mentioned_premise_binder(branch, &premise_binders)),
                    OpenPremise::Exists { body, .. } => {
                        mentioned_premise_binder(body, &premise_binders)
                    }
                };
                if let Some(binder) = mentions {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的第 {} 个前提依赖前提绑定 `?{binder}`：依赖前提暂不支持",
                            i + 1
                        ),
                    ));
                }
            }
            for (i, unless) in r.unlesses.iter().enumerate() {
                if let Some(binder) =
                    mentioned_premise_binder(&r.open_unless_text(unless), &premise_binders)
                {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的第 {} 个 unless 依赖前提绑定 `?{binder}`：依赖前提暂不支持",
                            i + 1
                        ),
                    ));
                }
            }
            if let Some(binder) = mentioned_premise_binder(&r.open_conclusion(), &premise_binders) {
                return Err(CheckError::at(
                    id,
                    format!("规则 `{rule}` 的结论依赖前提绑定 `?{binder}`：依赖前提暂不支持"),
                ));
            }
        }

        // The branch/witness selections are validated before any premise
        // comparison: the choice must name an existing premise and branch, its
        // kind must match the declared premise kind, and a witness must be a
        // concrete declared individual of the premise's domain type. The
        // selected branch or body instance is then the proposition the cited
        // node must prove.
        let selected = validate_premise_choices(env, rule, r, choices, &binding, true)
            .map_err(|message| CheckError::at(id, message))?;

        for (i, premise) in premises.iter().enumerate() {
            let proof = node_prop(cert, &cert.nodes[*premise]).ok_or_else(|| {
                CheckError::at(id, format!("前提 {premise} 是未闭合的缺口，不能充当前提"))
            })?;
            let actual = Expr::from(proof);
            let (expected, what) = match (&r.premises[i].kind, &selected[i]) {
                (PremiseKind::Plain(_), SelectedChoice::Plain) => (
                    close_pattern(&r.open_premise_plain(i), &binding),
                    format!("第 {} 个前提实例", i + 1),
                ),
                (PremiseKind::Or(_), SelectedChoice::Branch(branch)) => (
                    close_pattern(&r.open_branch(i, *branch), &binding),
                    format!("第 {} 个前提的第 {} 个析取分支", i + 1, branch + 1),
                ),
                (PremiseKind::Exists { binder, .. }, SelectedChoice::Witness(witness)) => {
                    let body = close_pattern(&r.open_exists_body(i), &binding);
                    let expected =
                        substitute_pattern_constants(&body, &[(binder.clone(), witness.clone())]);
                    (
                        expected,
                        format!("第 {} 个前提在见证 `{}` 下的体", i + 1, print_expr(witness)),
                    )
                }
                _ => {
                    // `validate_premise_choices` matched every premise kind to
                    // its choice already; reaching here would be an internal
                    // inconsistency rather than a clean pass.
                    return Err(CheckError::at(
                        id,
                        format!("规则 `{rule}` 的第 {} 个前提的选择与声明不一致", i + 1),
                    ));
                }
            };
            let expected_key = key(env, &expected).map_err(|m| CheckError::at(id, m))?;
            let actual_key = key(env, &actual).map_err(|m| CheckError::at(id, m))?;
            if expected_key != actual_key {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的{what}是 `{}`，而引用的节点 {premise} 证明的是 `{}`",
                        print_expr(&expected),
                        print_expr(&actual)
                    ),
                ));
            }
        }

        // Every guard of this instance is re-judged here: the declared guard
        // is rebuilt from the environment's rule, its instance form from the
        // rule plus the recorded bindings, and the comparison is evaluated by
        // the kernel. The recorded `expression`, `instance` and `holds` are
        // compared with that result — the recorded boolean is never trusted.
        // A guard that does not hold makes the step invalid: an instance
        // condition that is false means the rule must not fire.
        validate_guard_records(
            env,
            rule,
            r,
            &binding,
            guards,
            &format!("规则 `{rule}` 的实例"),
            GuardMode::Fired,
        )
        .map_err(|message| CheckError::at(id, message))?;

        let actual = Expr::from(conclusion);
        let expected = close_pattern(&r.open_conclusion(), &binding);

        // The arithmetic step. `computed` is the rule's conclusion with the
        // bindings substituted, *before* the kernel evaluated the built-in
        // arithmetic. A step whose instance really computes something must
        // record it: without the field a reader (and this checker) could not
        // tell "no arithmetic happened" from "the arithmetic step was left
        // out", and the recorded number would be the only trace of the
        // computation. Steps whose instance contains no arithmetic may omit it.
        let evaluated = evaluate_arithmetic(env, &expected).map_err(|error| {
            CheckError::at(
                id,
                format!(
                    "规则 `{rule}` 的实例结论无法计算：{error}（结论写的是「{}」）",
                    print_expr(&expected)
                ),
            )
        })?;
        let arithmetic_changed = evaluated != expected;
        if arithmetic_changed && computed.is_none() {
            return Err(CheckError::at(
                id,
                format!(
                    "规则 `{rule}` 的实例结论「{}」含可计算的算术表达式，\
                     但没有记录未求值形式（节点的 `computed` 字段）：\
                     算术步骤必须显式记录，不能只凭结论里的数值",
                    print_expr(&expected)
                ),
            ));
        }
        // `computed` records a computation that actually happened. A step with
        // no arithmetic, or one whose arithmetic leaves the instance unchanged,
        // has nothing to record: accepting `computed == conclusion` would make
        // the tree print `计算：X = X`, inventing a computation step that the
        // rule never performed.
        if computed.is_some() && !arithmetic_changed {
            return Err(CheckError::at(
                id,
                format!(
                    "规则 `{rule}` 的实例结论「{}」按绑定替换后求值前后相同：\
                     该步没有算术，不应记录计算形式（节点的 `computed` 字段）",
                    print_expr(&expected)
                ),
            ));
        }
        if let Some(computed) = computed {
            let recorded = Expr::from(computed);
            if !is_closed(&recorded) {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}` 计算前的结论「{}」不是闭合命题：算术步骤必须按已绑定的参数算出",
                        print_expr(&recorded)
                    ),
                ));
            }
            // Structural comparison with the instance the checker rebuilt from
            // the environment's rule declaration and the recorded bindings: the
            // operation name and every operand are part of the record. Editing
            // a number in the computed form, or swapping `add` for `mul`,
            // therefore fails here even though the recorded conclusion still
            // looks like one of the values.
            if expression_key(&recorded) != expression_key(&expected) {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}` 计算前的结论是 `{}`，而规则与绑定确定的实例是 `{}`：\
                         算术步骤与规则不一致",
                        print_expr(&recorded),
                        print_expr(&expected)
                    ),
                ));
            }
            // The recorded conclusion must be the value, not the expression
            // it was computed from. `computed` and `conclusion` saying the
            // same thing means no evaluation separates them.
            if expression_key(&recorded) == expression_key(&actual) {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的结论「{}」与计算前形式相同：该步没有算术，\
                         不应记录计算形式（节点的 `computed` 字段）",
                        print_expr(&actual)
                    ),
                ));
            }
        }

        // The recorded conclusion must be that instance's value. Both sides are
        // compared through their normal forms, which applies the built-in
        // arithmetic, so `合计 甲 (add 3000 2000)` equals `合计 甲 5000`.
        let expected_key = key(env, &expected).map_err(|m| CheckError::at(id, m))?;
        let actual_key = key(env, &actual).map_err(|m| CheckError::at(id, m))?;
        if expected_key != actual_key {
            return Err(CheckError::at(
                id,
                format!(
                    "绑定确立的实例结论是 `{}`，而本步写的是 `{}`",
                    print_expr(&expected),
                    print_expr(&actual)
                ),
            ));
        }

        for unless in &r.unlesses {
            let closed = close_pattern(&r.open_unless_text(unless), &binding);
            if proved_contains(env, &proved, &closed)
                .map_err(|message| CheckError::at(id, message))?
            {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}` 的阻断条件「{}」已成立，本步不该成立",
                        print_expr(&closed)
                    ),
                ));
            }
            let Some(possible) = possible.as_ref() else {
                // The pre-scan computes the closure for every rule step with
                // an `unless`; reaching this point without it would be an
                // internal inconsistency, not a clean pass.
                return Err(CheckError::at(
                    id,
                    format!("规则 `{rule}` 有阻断条件，但环境闭包没有计算：内部检查状态不一致"),
                ));
            };
            match closure::contains(env, possible, &closed)
                .map_err(|message| CheckError::at(id, message))?
            {
                Some(closure::PossibleMatch::Fact) => {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的阻断条件「{}」可能由环境规则推出，但证书没有给出它的推导；\
                             请补 blocker 证明，或缩小规则/环境",
                            print_expr(&closed)
                        ),
                    ));
                }
                Some(closure::PossibleMatch::Opaque) => {
                    return Err(CheckError::at(
                        id,
                        format!(
                            "规则 `{rule}` 的阻断条件「{}」无法确认阻断状态：\
                             环境中有无法静态求值的规则可能推出该阻断条件",
                            print_expr(&closed)
                        ),
                    ));
                }
                None => {}
            }
            if closure::concrete_head(env, &closed)
                .map_err(|m| CheckError::at(id, m))?
                .is_none()
            {
                return Err(CheckError::at(
                    id,
                    format!(
                        "规则 `{rule}`：阻断条件没有可提取的谓词头，无法确认阻断状态（「{}」）",
                        print_expr(&closed)
                    ),
                ));
            }
        }
    }

    // The witness table is checked after every step is rebuilt: each listed
    // witness must be a derivation step whose conclusion is the group's
    // proposition, witnesses in one group must be independent, and the root,
    // when it is a derivation step, must be one of its conclusion's witnesses.
    validate_alternatives(env, cert)?;

    // A gap candidate's applicability record explains why the rule cannot
    // supply the missing conclusion. It is recomputed from the candidate's own
    // bindings and held premises (checked against the rule's declaration)
    // against the environment's registered occurrences, so an unrelated
    // fact's date cannot impersonate this candidate's event.
    for (id, node) in cert.nodes.iter().enumerate() {
        let Node::Gap {
            proposition,
            candidates,
            axiom_candidates,
            ..
        } = node
        else {
            continue;
        };
        // The gap proposition is still a proposition the certificate states:
        // it is type-checked against the kernel like every other node
        // proposition, so a free rewrite that leaves the proposition sort is
        // rejected at the logical layer even when the gap has no target to
        // bind against.
        kernel_check::check(env, &Ctx::new(), &Expr::from(proposition), &Expr::Sort(0))
            .map_err(|error| CheckError::at(id, format!("缺口命题不是命题：{error}")))?;
        validate_gap_axiom_candidates(env, id, axiom_candidates)?;
        for (index, candidate) in candidates.iter().enumerate() {
            validate_candidate_applicability(
                env,
                cert,
                index,
                proposition,
                candidate,
                &fact_occurrences,
                &proved,
            )
            .map_err(|message| CheckError::at(id, message))?;
        }
    }

    // Every recorded conflict resolution is validated independently of the
    // reasoner, against the priority graph rebuilt from the kernel ledger.
    // This happens before the root is judged so a forged resolution is
    // reported even when the root does not take part in it.
    let priority = PriorityGraph::from_env(env)?;
    let mut priority_edges_checked = 0;
    for (index, conflict) in cert.conflicts.iter().enumerate() {
        // A conflict records two propositions. Check them with the same
        // criterion as node propositions before reading what the record claims
        // about their provenances or resolution.
        for (label, proposition) in [("左", &conflict.left), ("右", &conflict.right)] {
            kernel_check::check(env, &Ctx::new(), &Expr::from(proposition), &Expr::Sort(0))
                .map_err(|error| CheckError {
                    node: None,
                    message: format!("第 {} 个冲突的{label}侧不是命题：{error}", index + 1),
                })?;
        }
        validate_provenance(env, cert, &facts, index, conflict)?;
        priority_edges_checked += validate_resolution(env, &priority, cert, index, conflict)?;
    }

    // A certificate is user-supplied, so the checker cannot assume the
    // producer recorded every conflict. Every conclusion the root reaches is
    // compared with every environment fact that seeds a derivation: a fact
    // the certificate omits from its `conflicts` array must not leave the
    // conclusion looking proved. The scan runs after the recorded conflicts
    // were validated, so a forged record is reported on its own terms first.
    // A display projection (one side of a conflict) has no certificate-wide
    // conflict records by construction; `check_display_projection` skips this scan.
    if completeness {
        validate_conflict_completeness(env, cert, &facts)?;
    }

    // An `open_concept` obligation is not free text: it is recomputed from the
    // environment's markers and the proof graph reachable from the root. The
    // check refuses a certificate that dropped it, invented it or edited its
    // node list or description, so an open concept can never be certified as
    // an unconditional conclusion by deleting one obligation.
    validate_open_concept_obligations(env, cert)?;
    validate_obligation_kinds(cert)?;

    let root_proved = cert
        .root
        .is_some_and(|root| node_prop(cert, &cert.nodes[root]).is_some());
    let root_is_assumption = cert
        .root
        .is_some_and(|root| matches!(&cert.nodes[root], Node::Assumption { .. }));
    let mut root_conflict_unresolved = false;
    let conflict_resolved = match cert.root {
        Some(root) => match node_prop(cert, &cert.nodes[root]) {
            Some(proposition) => {
                let status = root_conflict_status(env, cert, root, proposition)?;
                root_conflict_unresolved = status.unresolved;
                status.resolved
            }
            None => false,
        },
        None => false,
    };
    Ok(CheckReport {
        root_proved,
        root_is_assumption,
        assumption_count: cert.assumptions.len(),
        conflict_resolved,
        root_conflict_unresolved,
        requires_human: !cert.open_obligations.is_empty(),
        // Every recorded priority edge has just been validated; a failure
        // returned above. This is true even when there is no such edge.
        priority_sources_checked: true,
        priority_edges_checked,
        nodes_checked: cert.nodes.len(),
    })
}

/// What the recorded conflicts say about the root.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct RootConflict {
    /// The root takes part in a defeat and is on the winning side.
    resolved: bool,
    /// The root takes part in an accepted unresolved conflict: two facts stand
    /// undecided, so the root is not a settled conclusion.
    unresolved: bool,
}

/// Check the root proposition against the certificate's recorded conflicts.
///
/// A root on the losing side makes the certificate invalid. A root on the
/// winning side is allowed and reports `resolved`; a root that takes no side
/// reports neither. An unresolved conflict normally makes the root invalid —
/// the root is not a conclusion. The exception is
/// [`UnresolvedReason::ConflictingAssumptions`]: a certificate can honestly
/// record that two facts, both strict or both claims, stand undecided. That is
/// a factual dispute, not a forged proof, so the check passes and reports
/// `unresolved`; the CLI turns that into exit `1` and never calls the root
/// proved. Every other unresolved reason still rejects the root, because it
/// says the derivation itself is incomplete (lost witnesses, undeclared or
/// unusable priorities).
///
/// The resolution itself was already validated by [`validate_resolution`], so
/// a root that reaches this point is not relying on a forged priority.
fn root_conflict_status(
    env: &Env,
    cert: &Certificate,
    root: NodeId,
    proposition: &CertExpr,
) -> Result<RootConflict, CheckError> {
    let root_key = key(env, &Expr::from(proposition)).map_err(|m| CheckError::at(root, m))?;
    let mut status = RootConflict::default();
    for (index, conflict) in cert.conflicts.iter().enumerate() {
        let left = key(env, &Expr::from(&conflict.left)).map_err(|m| CheckError::at(root, m))?;
        let right = key(env, &Expr::from(&conflict.right)).map_err(|m| CheckError::at(root, m))?;
        let side = if left == root_key {
            Side::Left
        } else if right == root_key {
            Side::Right
        } else {
            continue;
        };
        match &conflict.resolution {
            Resolution::Unresolved {
                reason: UnresolvedReason::ConflictingAssumptions,
            } => {
                // Both sides are facts and nobody has an order: the
                // certificate records the standoff instead of hiding it. The
                // unresolved conflict keeps the run from a clean proof (the
                // CLI exits `1`), but it is not a malformed certificate.
                status.unresolved = true;
            }
            Resolution::Unresolved { .. } => {
                return Err(CheckError::at(
                    root,
                    format!(
                        "根命题「{}」处于第 {} 个冲突的未决状态，不能作为结论",
                        print_expr(&Expr::from(proposition)),
                        index + 1
                    ),
                ));
            }
            Resolution::Defeated { winner, .. } if winner != &side => {
                return Err(CheckError::at(
                    root,
                    format!(
                        "根命题「{}」在第 {} 个冲突中位于败方，不能作为结论",
                        print_expr(&Expr::from(proposition)),
                        index + 1
                    ),
                ));
            }
            Resolution::Defeated { .. } => status.resolved = true,
        }
    }
    Ok(status)
}

/// The largest number of (root-reachable conclusion, environment fact) pairs
/// the conflict-completeness scan compares.
///
/// The scan is quadratic: every conclusion the root reaches is compared with
/// every environment fact that has a conflict view. Exceeding the bound is an
/// error, never a partial check: the certificate is refused rather than
/// scanned halfway and reported clean for the part that was looked at.
const MAX_CONFLICT_COMPARISONS: usize = 1_000_000;

/// The conflict-completeness scan's work budget: `conclusions × facts`.
///
/// Exceeding the bound (or an overflow) is an error naming both counts; it is
/// never a signal to scan a prefix and report the rest clean. Kept as its own
/// function so the bound itself is unit-tested.
fn conflict_comparison_budget(conclusions: usize, facts: usize) -> Result<usize, CheckError> {
    let comparisons = conclusions.checked_mul(facts).ok_or_else(|| CheckError {
        node: None,
        message: format!("冲突完备性检查规模溢出：{conclusions} 个根可达结论 × {facts} 条环境事实"),
    })?;
    if comparisons > MAX_CONFLICT_COMPARISONS {
        return Err(CheckError {
            node: None,
            message: format!(
                "冲突完备性检查规模超过上限 {MAX_CONFLICT_COMPARISONS}：\
                 {conclusions} 个根可达结论 × {facts} 条环境事实 = {comparisons} 次比较；\
                 证书或环境过大，无法完整检查"
            ),
        });
    }
    Ok(comparisons)
}

/// One environment fact as the conflict relation reads it.
struct EnvironmentConflict {
    /// The declaration's name, named by a diagnostic.
    declaration: String,
    /// The identity the ledger registers, in the certificate's wire form.
    identity: FactIdentity,
    /// Normalized structural key of the proposition.
    key: String,
    /// Predicate-headed view of the proposition.
    view: ConflictView,
    /// The normalized proposition, for the diagnostic.
    proposition: Expr,
}

/// One conclusion the root reaches, as the conflict relation reads it.
struct ReachableConclusion {
    /// The node that states the conclusion.
    node: NodeId,
    /// Normalized structural key of the proposition.
    key: String,
    /// Predicate-headed view of the proposition.
    view: ConflictView,
    /// The normalized proposition, for the diagnostic.
    proposition: Expr,
    /// How the proposition is supported, as the reasoner would read it.
    support: ConclusionSupport,
}

/// How a reachable conclusion is supported.
///
/// The reasoner prefers a registered fact over a derivation when the same
/// proposition is both: the fact is its evidence. A conclusion whose
/// proposition appears in the certificate's assumption table or is registered
/// by the environment is therefore read as a fact, which decides whether a
/// conflict is a fact-versus-fact or fact-versus-conclusion standoff.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConclusionSupport {
    /// The proposition is a fact with this identity.
    Fact(FactIdentity),
    /// The proposition is derived: a rule application, an interpretation
    /// application or a universal instance.
    Derived,
}

/// The resolution the shared conflict model demands for one pair.
enum ExpectedResolution {
    /// One side must be recorded as the winner.
    Defeated { winner: Side },
    /// Neither side may win; the recorded reason must match.
    Unresolved { reason: UnresolvedReason },
}

/// Check that every conclusion reachable from the root records its conflicts
/// with the environment's facts.
///
/// This is the completeness side of the conflict layer: [`validate_resolution`]
/// checks the conflicts a certificate records, but a certificate written by a
/// third party can simply omit one. Every conclusion on the root's proof graph
/// is therefore compared, through the same [`crate::conflict::in_conflict`]
/// judgement the reasoner uses, with every environment fact that seeds a
/// derivation (a `disputed` fact asserts only what the other side claims and
/// takes part in no derivation). A conflict found this way must already be
/// recorded, with the resolution the conflict model gives it:
///
/// * a strict fact (`verified` / `stipulated`) wins against a rule conclusion,
///   an interpretation conclusion, a universal instance and a claim; two
///   strict facts have no order, so a conclusion that is itself a strict fact
///   must record the standoff as `conflicting_assumptions` (a recorded defeat
///   is refused);
/// * a claim (`user_asserted` / `assumed`) never beats an assumption, a rule
///   conclusion or a universal instance: the conflict must be recorded as
///   `conflicting_assumptions` (two facts) or `non_strict_fact` (a claim
///   facing a conclusion), never as a defeat.
///
/// A fact a recorded conflict already removed from the fact base does not
/// take part: an unresolved conflict removes both sides, a defeat removes the
/// loser, and removals only accumulate (the reasoner's fixed point never
/// re-adds one). That keeps the scan aligned with the producer instead of
/// demanding a record for a fact the derivation itself set aside. Conflicts
/// between two conclusions with no environment fact involved are not
/// reconstructed; only the certificate's recorded ones are validated.
fn validate_conflict_completeness(
    env: &Env,
    cert: &Certificate,
    facts: &[EnvironmentFact],
) -> Result<(), CheckError> {
    let Some(root) = cert.root else {
        // No root, no proved conclusion: nothing the root could rely on.
        return Ok(());
    };

    // The recorded conflicts decide two things: which pairs are accounted for,
    // and which propositions the derivation's fact base no longer holds.
    let mut recorded: Vec<(String, String)> = Vec::with_capacity(cert.conflicts.len());
    let mut removed: BTreeSet<String> = BTreeSet::new();
    for (index, conflict) in cert.conflicts.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 个冲突：{message}", index + 1),
        };
        let left = key(env, &Expr::from(&conflict.left)).map_err(fail)?;
        let right = key(env, &Expr::from(&conflict.right)).map_err(fail)?;
        match &conflict.resolution {
            Resolution::Unresolved { .. } => {
                removed.insert(left.clone());
                removed.insert(right.clone());
            }
            Resolution::Defeated { winner, .. } => {
                let loser = match winner {
                    Side::Left => &right,
                    Side::Right => &left,
                };
                removed.insert(loser.clone());
            }
        }
        recorded.push((left, right));
    }
    let mut recorded_by_pair: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
    for (index, (left, right)) in recorded.iter().enumerate() {
        let pair = if left <= right {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        };
        recorded_by_pair.entry(pair).or_default().push(index);
    }

    // The assumption table and the environment's fact registrations both make
    // a proposition a fact rather than a derivation. The kernel owns the
    // identity and the certificate's table uses the wire form, so both are
    // converted before they are compared.
    let mut assumption_identities: BTreeMap<String, FactIdentity> = BTreeMap::new();
    for (index, entry) in cert.assumptions.iter().enumerate() {
        let key = key(env, &Expr::from(&entry.proposition)).map_err(|message| CheckError {
            node: None,
            message: format!("第 {} 条假设：{message}", index + 1),
        })?;
        assumption_identities.entry(key).or_insert(entry.identity);
    }
    let mut environment_identities: BTreeMap<String, FactIdentity> = BTreeMap::new();
    for fact in facts {
        if !fact.identity.seeds_derivation() {
            continue;
        }
        environment_identities
            .entry(fact.key.clone())
            .or_insert_with(|| FactIdentity::from(&fact.identity));
    }

    // Only conclusions that state a proposition take part; a gap states
    // nothing. A proposition without a predicate head (a quantified or opaque
    // statement) has no declared conflict relation and is skipped by `view`,
    // exactly as the reasoner skips it.
    let declarations = Declarations::from_env(env);
    let mut conclusions: Vec<ReachableConclusion> = Vec::new();
    for node in reachable_nodes(cert, root) {
        let Some(proposition) = node_prop(cert, &cert.nodes[node]) else {
            continue;
        };
        let expression = Expr::from(proposition);
        let key = key(env, &expression).map_err(|message| CheckError::at(node, message))?;
        let Some(view) = conflict_view(env, &expression).map_err(|m| CheckError::at(node, m))?
        else {
            continue;
        };
        let support = match &cert.nodes[node] {
            Node::Assumption { assumption } => {
                let entry = cert.assumptions.get(*assumption).ok_or_else(|| {
                    CheckError::at(
                        node,
                        format!(
                            "引用了不存在的假设 {assumption}：证书只有 {} 条假设",
                            cert.assumptions.len()
                        ),
                    )
                })?;
                ConclusionSupport::Fact(entry.identity)
            }
            _ => match assumption_identities
                .get(&key)
                .or_else(|| environment_identities.get(&key))
            {
                Some(identity) => ConclusionSupport::Fact(*identity),
                None => ConclusionSupport::Derived,
            },
        };
        conclusions.push(ReachableConclusion {
            node,
            key,
            view,
            proposition: expression,
            support,
        });
    }

    // A gap root proves nothing and has no premise link, so its proof graph
    // holds no conclusion. There is nothing to compare, and the environment
    // facts need not be normalized for this certificate at all.
    if conclusions.is_empty() {
        return Ok(());
    }

    // Environment facts that already left the fact base through a recorded
    // conflict are not compared again, and a disputed fact never seeds a
    // derivation: it is not evidence and cannot be an opposing side.
    let mut environment_conflicts: Vec<EnvironmentConflict> = Vec::new();
    for fact in facts {
        if !fact.identity.seeds_derivation() || removed.contains(&fact.key) {
            continue;
        }
        let Some(view) = conflict_view(env, &fact.proposition).map_err(|message| CheckError {
            node: None,
            message: format!("环境事实 `{}`：{message}", escape_control(&fact.name)),
        })?
        else {
            continue;
        };
        environment_conflicts.push(EnvironmentConflict {
            declaration: fact.name.clone(),
            identity: FactIdentity::from(&fact.identity),
            key: fact.key.clone(),
            view,
            proposition: fact.proposition.clone(),
        });
    }

    // The scan is quadratic; a certificate or environment beyond the bound is
    // refused as a whole. Counting before scanning makes the refusal
    // independent of which pairs would have matched first.
    conflict_comparison_budget(conclusions.len(), environment_conflicts.len())?;

    for conclusion in &conclusions {
        for fact in &environment_conflicts {
            if !in_conflict(&declarations, &conclusion.view, &fact.view) {
                continue;
            }
            let pair = if conclusion.key <= fact.key {
                (conclusion.key.clone(), fact.key.clone())
            } else {
                (fact.key.clone(), conclusion.key.clone())
            };
            let matches = recorded_by_pair
                .get(&pair)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            if matches.is_empty() {
                return Err(CheckError::at(
                    conclusion.node,
                    missing_conflict_message(conclusion, fact),
                ));
            }
            for index in matches {
                // The side the environment fact occupies in this record.
                let fact_side = if recorded[*index].0 == fact.key {
                    Side::Left
                } else {
                    Side::Right
                };
                validate_expected_resolution(conclusion, fact, fact_side, &cert.conflicts[*index])?;
            }
        }
    }
    Ok(())
}

/// The diagnostic for a reachable conclusion whose conflict with `fact` the
/// certificate does not record.
fn missing_conflict_message(
    conclusion: &ReachableConclusion,
    fact: &EnvironmentConflict,
) -> String {
    let base = format!(
        "结论「{}」与环境登记的{}事实「{}」（声明 `{}`）冲突",
        print_expr(&conclusion.proposition),
        fact.identity.label_zh(),
        print_expr(&fact.proposition),
        escape_control(&fact.declaration)
    );
    match (is_strict(fact.identity), conclusion.support) {
        // Two strict facts have no order between them: the honest record is an
        // unresolved conflict, not a defeat.
        (true, ConclusionSupport::Fact(identity)) if is_strict(identity) => format!(
            "{base}，而该节点也登记为{}；两侧都是严格事实，证书必须把它记录为未决冲突\
             （conflicting_assumptions），但没有记录",
            identity.label_zh()
        ),
        (true, _) => format!("{base}；这个严格事实必须胜出，但证书没有记录该冲突"),
        (false, ConclusionSupport::Fact(identity)) if is_strict(identity) => format!(
            "{base}；该节点登记为{}，严格事实应当胜出，但证书没有记录该冲突",
            identity.label_zh()
        ),
        (false, _) => format!("{base}；证书必须把它记录为未决冲突，但没有记录"),
    }
}

/// Validate the resolution a recorded conflict gives for the pair
/// `(conclusion, fact)`, where `fact_side` is the side the fact occupies.
fn validate_expected_resolution(
    conclusion: &ReachableConclusion,
    fact: &EnvironmentConflict,
    fact_side: Side,
    conflict: &Conflict,
) -> Result<(), CheckError> {
    let expected = if is_strict(fact.identity) {
        match conclusion.support {
            // Two strict facts have no order between them. The conflict is
            // honest and unresolved, never a defeat: `resolve` records
            // `conflicting_assumptions`, and the certificate must do the
            // same. A root here stays a conditional proof; the unresolved
            // conflict makes the CLI exit `1`.
            ConclusionSupport::Fact(identity) if is_strict(identity) => {
                ExpectedResolution::Unresolved {
                    reason: UnresolvedReason::ConflictingAssumptions,
                }
            }
            _ => ExpectedResolution::Defeated { winner: fact_side },
        }
    } else {
        match conclusion.support {
            // A strict conclusion outranks a claim: the reasoner records the
            // defeat with the conclusion's side winning.
            ConclusionSupport::Fact(identity) if is_strict(identity) => {
                ExpectedResolution::Defeated {
                    winner: match fact_side {
                        Side::Left => Side::Right,
                        Side::Right => Side::Left,
                    },
                }
            }
            // Two claims are both unproved.
            ConclusionSupport::Fact(_) => ExpectedResolution::Unresolved {
                reason: UnresolvedReason::ConflictingAssumptions,
            },
            // A claim facing a derived conclusion: neither side wins.
            ConclusionSupport::Derived => ExpectedResolution::Unresolved {
                reason: UnresolvedReason::NonStrictFact {
                    identity: fact.identity,
                },
            },
        }
    };

    let base = format!(
        "结论「{}」与环境登记的{}事实「{}」（声明 `{}`）冲突",
        print_expr(&conclusion.proposition),
        fact.identity.label_zh(),
        print_expr(&fact.proposition),
        escape_control(&fact.declaration)
    );
    match expected {
        ExpectedResolution::Defeated { winner } => match &conflict.resolution {
            Resolution::Defeated {
                winner: actual,
                basis: ResolutionBasis::Assumption,
            } if actual == &winner => Ok(()),
            Resolution::Defeated { winner: actual, .. } if actual != &winner => {
                Err(CheckError::at(
                    conclusion.node,
                    format!(
                        "{base}；证书判为{}胜出，但按冲突模型胜出的是{}",
                        side_label(*actual),
                        side_label(winner)
                    ),
                ))
            }
            Resolution::Defeated { .. } => Err(CheckError::at(
                conclusion.node,
                format!("{base}；严格事实胜出必须以事实为裁决依据，而证书记录的不是"),
            )),
            Resolution::Unresolved { .. } => Err(CheckError::at(
                conclusion.node,
                format!(
                    "{base}；证书把该冲突记录为未决，但{}是严格事实，应当胜出",
                    if winner == fact_side {
                        format!("{}事实", fact.identity.label_zh())
                    } else {
                        format!("登记为{}的该节点", fact.identity.label_zh())
                    }
                ),
            )),
        },
        ExpectedResolution::Unresolved { reason } => match &conflict.resolution {
            Resolution::Unresolved { reason: recorded } if recorded == &reason => Ok(()),
            Resolution::Unresolved { reason: recorded } => Err(CheckError::at(
                conclusion.node,
                format!("{base}；证书记录的未决原因与事实身份不符：{recorded:?}，应为 {reason:?}"),
            )),
            Resolution::Defeated { winner, .. } => Err(CheckError::at(
                conclusion.node,
                format!(
                    "{base}；证书把该冲突记为{}胜出，但按冲突模型它应当未决（{reason:?}）",
                    side_label(*winner)
                ),
            )),
        },
    }
}

/// The nodes reachable from `root` by premise links.
///
/// The certificate's node references were validated before this scan runs, so
/// the walk cannot leave the node array; the visited set also makes a repeated
/// reference harmless. A [`Node::Gap`] proves nothing and has no premise
/// reference, so it contributes no conclusion.
fn reachable_nodes(cert: &Certificate, root: NodeId) -> BTreeSet<NodeId> {
    let mut reachable: BTreeSet<NodeId> = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if !reachable.insert(id) {
            continue;
        }
        match &cert.nodes[id] {
            Node::Assumption { .. } => {}
            Node::RuleApplication { premises, .. } => pending.extend(premises.iter().copied()),
            Node::InterpretationApplication { premise, .. } => pending.push(*premise),
            Node::AxiomInstance { .. } | Node::Gap { .. } => {}
        }
    }
    reachable
}

/// The environment's declared priority order, rebuilt from the kernel ledger.
///
/// This is the checker's own graph; it shares no code with the reasoner. Nodes
/// are the environment's rules, edges are top-level `priority` declarations
/// and rule-internal `defeated_by` / `prefer` clauses of one package.
struct PriorityGraph {
    /// Every rule name of the environment.
    rules: BTreeSet<String>,
    /// Declared edges, keyed by `(winner, loser)`.
    declared: BTreeMap<(String, String), Vec<PriorityEdge>>,
    /// Environment condition templates aligned index-wise with [`declared`]:
    /// the recorded certificate holds evaluated records, so the checker keeps
    /// the kernel-side templates here to rebuild them.
    templates: BTreeMap<(String, String), Vec<Vec<Expr>>>,
    /// Edges between different components, i.e. the ones that can decide a
    /// conflict. An edge inside a cycle can never decide anything.
    effective: BTreeMap<String, BTreeSet<String>>,
}

impl PriorityGraph {
    fn from_env(env: &Env) -> Result<Self, CheckError> {
        let rules: BTreeSet<String> = env
            .rules()
            .iter()
            .map(|decl| decl.name.to_string())
            .collect();
        let mut declared: BTreeMap<(String, String), Vec<PriorityEdge>> = BTreeMap::new();
        let mut templates: BTreeMap<(String, String), Vec<Vec<Expr>>> = BTreeMap::new();
        for priority in env.priorities() {
            // An order whose endpoint is not a declared rule cannot order a
            // derivation, so it is never one of the edges between two rules.
            if !rules.contains(priority.winner.as_ref()) || !rules.contains(priority.loser.as_ref())
            {
                continue;
            }
            insert_declared(
                &mut declared,
                &mut templates,
                PriorityEdge {
                    winner: priority.winner.to_string(),
                    loser: priority.loser.to_string(),
                    origin: PriorityOrigin::PriorityDeclaration {
                        declared_in: priority.declared_in.to_string(),
                        sources: priority.sources.iter().map(Source::from).collect(),
                    },
                    conditions: Vec::new(),
                },
                priority.condition.clone(),
            );
        }
        for decl in env.rules() {
            let DeclKind::Rule(rule) = &decl.kind else {
                continue;
            };
            for (clause, targets) in [
                (PriorityClause::DefeatedBy, &rule.exceptions),
                (PriorityClause::Prefer, &rule.prefers),
            ] {
                for target in targets {
                    let target_name = target.rule.as_ref();
                    let Some(target_decl) = env.get(target_name) else {
                        continue;
                    };
                    let DeclKind::Rule(target_rule) = &target_decl.kind else {
                        continue;
                    };
                    // The loader refuses a cross-package clause; a directly
                    // built environment must not hide one from this checker.
                    if target_rule.declared_in != rule.declared_in {
                        return Err(CheckError {
                            node: None,
                            message: format!(
                                "环境中的规则 `{}` 用 `{}` 指向另一个包 `{}` 的规则 `{}`；\
                                 跨包优先关系必须用顶层 priority 声明，规则内子句只用于同一包内",
                                decl.name,
                                clause_label(clause),
                                package_label(target_rule.declared_in.as_deref()),
                                target_name
                            ),
                        });
                    }
                    let (winner, loser) = match clause {
                        PriorityClause::DefeatedBy => {
                            (target_name.to_string(), decl.name.to_string())
                        }
                        PriorityClause::Prefer => (decl.name.to_string(), target_name.to_string()),
                    };
                    insert_declared(
                        &mut declared,
                        &mut templates,
                        PriorityEdge {
                            winner,
                            loser,
                            origin: PriorityOrigin::RuleClause {
                                declaring_rule: decl.name.to_string(),
                                clause,
                                rule_sources: decl.sources.iter().map(Source::from).collect(),
                            },
                            conditions: Vec::new(),
                        },
                        target.condition.clone(),
                    );
                }
            }
        }
        let mut adjacency: BTreeMap<String, Vec<String>> = rules
            .iter()
            .map(|name| (name.clone(), Vec::new()))
            .collect();
        for (winner, loser) in declared.keys() {
            if let Some(neighbors) = adjacency.get_mut(winner) {
                neighbors.push(loser.clone());
            }
        }
        for neighbors in adjacency.values_mut() {
            neighbors.sort();
            neighbors.dedup();
        }
        let scc = components(&adjacency);
        let mut effective: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (winner, losers) in &adjacency {
            for loser in losers {
                if scc.get(winner) != scc.get(loser) {
                    effective
                        .entry(winner.clone())
                        .or_default()
                        .insert(loser.clone());
                }
            }
        }
        Ok(PriorityGraph {
            rules,
            declared,
            templates,
            effective,
        })
    }

    fn is_effective(&self, winner: &str, loser: &str) -> bool {
        self.effective
            .get(winner)
            .is_some_and(|beaten| beaten.contains(loser))
    }

    fn beats(&self, winners: &[String], losers: &[String]) -> bool {
        !winners.is_empty()
            && !losers.is_empty()
            && winners
                .iter()
                .all(|winner| losers.iter().all(|loser| self.is_effective(winner, loser)))
    }

    /// The environment condition templates for the declaration matching a
    /// recorded edge, aligned with the declaration that the declaration
    /// consistency check already confirmed identical.
    fn templates_for(&self, edge: &PriorityEdge) -> Option<&[Expr]> {
        let declarations = self
            .declared
            .get(&(edge.winner.clone(), edge.loser.clone()))?;
        let template_lists = self
            .templates
            .get(&(edge.winner.clone(), edge.loser.clone()))?;
        declarations
            .iter()
            .position(|declared| same_declaration(declared, edge))
            .map(|index| template_lists[index].as_slice())
    }

    /// Whether the environment declares the same order as this recorded edge,
    /// ignoring the evaluated condition records.
    fn declaration_matches(&self, edge: &PriorityEdge) -> bool {
        self.declared
            .get(&(edge.winner.clone(), edge.loser.clone()))
            .map(|declarations| {
                declarations
                    .iter()
                    .any(|declared| same_declaration(declared, edge))
            })
            .unwrap_or(false)
    }

    /// Every declared edge between the two sides in either direction.
    fn declared_between(&self, left: &[String], right: &[String]) -> Vec<PriorityEdge> {
        let mut edges = Vec::new();
        for (winners, losers) in [(left, right), (right, left)] {
            for winner in winners {
                for loser in losers {
                    if let Some(declared) = self.declared.get(&(winner.clone(), loser.clone())) {
                        edges.extend(declared.iter().cloned());
                    }
                }
            }
        }
        edges.sort_by_key(PriorityEdge::sort_key);
        edges
    }
}

fn insert_declared(
    declared: &mut BTreeMap<(String, String), Vec<PriorityEdge>>,
    templates: &mut BTreeMap<(String, String), Vec<Vec<Expr>>>,
    edge: PriorityEdge,
    condition_templates: Vec<Expr>,
) {
    let key = (edge.winner.clone(), edge.loser.clone());
    declared.entry(key.clone()).or_default().push(edge);
    templates.entry(key).or_default().push(condition_templates);
}

fn clause_label(clause: PriorityClause) -> &'static str {
    match clause {
        PriorityClause::Prefer => "prefer",
        PriorityClause::DefeatedBy => "defeated_by",
    }
}

fn package_label(declared_in: Option<&str>) -> &str {
    declared_in.unwrap_or("无 namespace（案件/示例文件）")
}

/// Iterative Kosaraju over the priority graph. Nodes and neighbours are
/// ordered by name, so the component ids are reproducible.
fn components(adjacency: &BTreeMap<String, Vec<String>>) -> BTreeMap<String, u32> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut finished: Vec<String> = Vec::new();
    for start in adjacency.keys() {
        if visited.contains(start) {
            continue;
        }
        visited.insert(start.clone());
        let mut stack: Vec<(String, usize)> = vec![(start.clone(), 0)];
        while let Some(top) = stack.last_mut() {
            let neighbors = adjacency.get(&top.0).map(Vec::as_slice).unwrap_or(&[]);
            if top.1 < neighbors.len() {
                let next = neighbors[top.1].clone();
                top.1 += 1;
                if visited.insert(next.clone()) {
                    stack.push((next, 0));
                }
            } else {
                let (node, _) = stack.pop().expect("the DFS stack is not empty");
                finished.push(node);
            }
        }
    }

    let mut reverse: BTreeMap<String, Vec<String>> = adjacency
        .keys()
        .map(|name| (name.clone(), Vec::new()))
        .collect();
    for (winner, losers) in adjacency {
        for loser in losers {
            if let Some(predecessors) = reverse.get_mut(loser) {
                predecessors.push(winner.clone());
            }
        }
    }
    for predecessors in reverse.values_mut() {
        predecessors.sort();
        predecessors.dedup();
    }

    let mut component: BTreeMap<String, u32> = BTreeMap::new();
    let mut next_component = 0u32;
    for start in finished.iter().rev() {
        if component.contains_key(start) {
            continue;
        }
        let id = next_component;
        next_component += 1;
        component.insert(start.clone(), id);
        let mut stack = vec![start.clone()];
        while let Some(node) = stack.pop() {
            let predecessors = reverse.get(&node).map(Vec::as_slice).unwrap_or(&[]);
            for predecessor in predecessors {
                if !component.contains_key(predecessor) {
                    component.insert(predecessor.clone(), id);
                    stack.push(predecessor.clone());
                }
            }
        }
    }
    component
}

/// Validate the identity recorded for every assumption against the
/// environment.
///
/// The identity is evidence, not decoration: conflict resolution reads it to
/// decide whether a fact may defeat a rule conclusion or another fact. Three
/// rules follow:
///
/// * a `disputed` proposition records what the other side claims, so it is not
///   an assumption at all and cannot support a derivation;
/// * one proposition has exactly one identity. The same claim listed twice is
///   harmless, but the same proposition listed as both `verified` and
///   `user_asserted` would let the certificate choose the stronger identity
///   when it reads a conflict. Propositions are compared by kernel conversion,
///   so alpha- and eta-variants cannot list the same proposition twice under
///   two identities;
/// * the certificate's identity must agree with the loaded environment. A
///   proposition the environment registers as a fact has one recorded
///   identity, and the certificate cannot rewrite it. A strict identity
///   (`verified` / `stipulated`) must be backed by a matching loaded fact: a
///   certificate that merely claims a court found something is not evidence.
///   A non-strict identity may stand without a loaded fact, because a session
///   fact (`:given`, `:fact assumed`) is part of the certificate's own
///   context and the checker cannot verify its truth; the checker only verifies
///   that the certificate's resolution is consistent with the identity it
///   records.
fn validate_assumptions(
    env: &Env,
    cert: &Certificate,
    facts: &[EnvironmentFact],
) -> Result<(), CheckError> {
    // Pass 1: disputed identities and one identity per proposition. This
    // runs before the environment comparison so a certificate that lists the
    // same proposition twice is reported as such, not as a mismatch with the
    // environment.
    let mut recorded: Vec<(&CertExpr, FactIdentity)> = Vec::new();
    for (index, entry) in cert.assumptions.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 条假设：{message}", index + 1),
        };
        if entry.identity == FactIdentity::Disputed {
            return Err(fail(
                "争议事实不能作为假设：它断言的是对方的主张，不是已证明的命题".to_owned(),
            ));
        }
        let proposition = Expr::from(&entry.proposition);
        for (previous, previous_identity) in &recorded {
            let same = if *previous == &entry.proposition {
                true
            } else {
                convertible(env, &Ctx::new(), &Expr::from(*previous), &proposition)
                    .map_err(|error| fail(format!("无法判定两条假设是否为同一命题：{error}")))?
            };
            if same && previous_identity != &entry.identity {
                return Err(fail(format!(
                    "同一命题只能有一种事实身份：`{}` 已登记为{}，不能同时是{}",
                    print_expr(&proposition),
                    previous_identity.label_zh(),
                    entry.identity.label_zh()
                )));
            }
        }
        recorded.push((&entry.proposition, entry.identity));
    }

    // Pass 2: the identity must match the environment's registration. A
    // strict identity with no loaded fact is rejected: the certificate would
    // otherwise upgrade a session claim by editing one field.
    for (index, entry) in cert.assumptions.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 条假设：{message}", index + 1),
        };
        let proposition = Expr::from(&entry.proposition);
        let proposition_key = key(env, &proposition).map_err(fail)?;
        let certificate_identity = std_deduce_kernel::FactIdentity::from(&entry.identity);
        let mut found = false;
        let mut mismatched = None;
        let mut matched: Vec<&EnvironmentFact> = Vec::new();
        for fact in facts {
            let same = fact.key == proposition_key
                || convertible(env, &Ctx::new(), &fact.proposition, &proposition).map_err(
                    |error| {
                        fail(format!(
                            "无法判定假设命题是否与环境中事实 `{}` 等价：{error}",
                            fact.name
                        ))
                    },
                )?;
            if !same {
                continue;
            }
            found = true;
            if fact.identity != certificate_identity {
                mismatched = Some(FactIdentity::from(&fact.identity));
                break;
            }
            matched.push(fact);
        }
        if let Some(registered) = mismatched {
            return Err(fail(format!(
                "`{}` 在环境中登记为「{}」，证书写作「{}」",
                print_expr(&proposition),
                registered.label_zh(),
                entry.identity.label_zh()
            )));
        }
        if !found && is_strict(entry.identity) {
            return Err(fail(format!(
                "证书声称「{}」，但当前环境没有登记该命题的事实；\
                 严格身份必须来自已加载的事实声明",
                entry.identity.label_zh()
            )));
        }
        // The recorded sources are the registered fact's provenance, not free
        // text: when the proposition matches an environment registration, the
        // count, order and every source field must equal that registration's
        // sources. One proposition may be registered by more than one fact; the
        // recorded citation must match one of those registrations, namely the
        // fact the derivation relied on. A session fact the environment does not
        // register has no baseline to recompute against, so its citation is
        // session input.
        if !matched.is_empty() {
            let mut mismatch: Option<CheckError> = None;
            for fact in &matched {
                match compare_sources(&fact.sources, &entry.sources, |message| {
                    fail(format!("来源（sources）与环境登记的事实不一致：{message}"))
                }) {
                    Ok(()) => {
                        mismatch = None;
                        break;
                    }
                    Err(error) => mismatch = Some(error),
                }
            }
            if let Some(error) = mismatch {
                return Err(error);
            }
        }
    }
    Ok(())
}

/// One assumption's recorded occurrence, in the form the environment
/// declarations use.
type OccurrenceRecord = (Option<String>, Option<String>);

/// Validate every assumption's recorded event time and place against the
/// environment's fact registrations.
///
/// The applicability judgement reads occurrences from the fact ledger. A
/// certificate that writes an `occurred_at` the environment does not register,
/// or drops one it does register, would make its own reference dates
/// unreproducible. Comparisons use the kernel's equivalence for the
/// proposition and compare the occurrence pairs as a multiset, because one
/// proposition may be registered by more than one fact declaration and every
/// such registration becomes its own assumption record. A proposition the
/// environment does not register (a hand-registered reasoner assumption) can
/// record no occurrence, and a certificate that records one is rejected.
fn validate_assumption_occurrences(
    env: &Env,
    cert: &Certificate,
    facts: &[EnvironmentFact],
) -> Result<(), CheckError> {
    let mut environment: BTreeMap<String, Vec<OccurrenceRecord>> = BTreeMap::new();
    for fact in facts {
        // Only a fact that seeds the derivation becomes an assumption; a
        // disputed fact records what the other side claims and is skipped by
        // the reasoner.
        if !fact.identity.seeds_derivation() {
            continue;
        }
        environment
            .entry(fact.key.clone())
            .or_default()
            .push((fact.occurred_at.clone(), fact.occurred_in.clone()));
    }

    let mut recorded: BTreeMap<String, (String, Vec<OccurrenceRecord>)> = BTreeMap::new();
    for (index, entry) in cert.assumptions.iter().enumerate() {
        let proposition = Expr::from(&entry.proposition);
        let key = key(env, &proposition).map_err(|message| CheckError {
            node: None,
            message: format!("第 {} 条假设：{message}", index + 1),
        })?;
        let occurrence: OccurrenceRecord = (
            entry.occurred_at.as_ref().cloned(),
            entry.occurred_in.as_ref().cloned(),
        );
        recorded
            .entry(key)
            .or_insert_with(|| (print_expr(&proposition), Vec::new()))
            .1
            .push(occurrence);
    }

    for (key, (proposition, actual)) in recorded {
        let Some(expected) = environment.get(&key) else {
            if actual
                .iter()
                .any(|(date, place)| date.is_some() || place.is_some())
            {
                return Err(CheckError {
                    node: None,
                    message: format!(
                        "假设 `{proposition}` 记录了事件时间或地点，\
                         但当前环境没有登记该命题的事实：\
                         适用性依据的事件只能来自环境登记的事实"
                    ),
                });
            }
            continue;
        };
        // A duplicate assumption entry is redundant, not another occurrence:
        // the recorded occurrence pairs are compared as sets. Dropping a
        // registered occurrence or inventing one is still a mismatch.
        let expected: BTreeSet<OccurrenceRecord> = expected.iter().cloned().collect();
        let actual: BTreeSet<OccurrenceRecord> = actual.iter().cloned().collect();
        if expected != actual {
            return Err(CheckError {
                node: None,
                message: format!(
                    "假设 `{proposition}` 记录的事件时间/地点与环境登记的事实不一致：\
                     证书为 {}，环境为 {}",
                    occurrences_text(actual.iter()),
                    occurrences_text(expected.iter())
                ),
            });
        }
    }
    Ok(())
}

/// Render occurrence pairs for a diagnostic: `（事件时间 2020-01-01，地点 CN-HN）`.
fn occurrences_text<'a>(records: impl Iterator<Item = &'a OccurrenceRecord>) -> String {
    records
        .map(|(date, place)| {
            format!(
                "（事件时间 {}，地点 {}）",
                match date {
                    Some(date) => escape_control(date),
                    None => "未记录".to_owned(),
                },
                match place {
                    Some(place) => escape_control(place),
                    None => "未记录".to_owned(),
                }
            )
        })
        .collect::<Vec<_>>()
        .join("、")
}

/// The environment's registered occurrence records, keyed by the normalised
/// proposition key.
///
/// The reasoner's `instance_anchor` looks a referenced premise up by its
/// proposition key, not by the node that proves it. This index is built the
/// same way: every environment fact that seeds a derivation contributes its
/// `occurred_at` / `occurred_in` under its proposition key, in declaration-name
/// order (the order the ledger registers assumptions in). A premise proved by
/// a derived conclusion therefore still sees the occurrence the environment
/// registers for the same proposition, and a proposition with no registration
/// is the only thing marked missing.
fn fact_occurrence_index(facts: &[EnvironmentFact]) -> BTreeMap<String, Vec<OccurrenceRecord>> {
    let mut seeding: Vec<&EnvironmentFact> = facts
        .iter()
        .filter(|fact| fact.identity.seeds_derivation())
        .collect();
    seeding.sort_by(|left, right| left.name.cmp(&right.name));
    let mut index: BTreeMap<String, Vec<OccurrenceRecord>> = BTreeMap::new();
    for fact in seeding {
        index
            .entry(fact.key.clone())
            .or_default()
            .push((fact.occurred_at.clone(), fact.occurred_in.clone()));
    }
    index
}

/// The session values the certificate declares.
///
/// An exported certificate records them in its environment identity, and the
/// checker recomputes the judgement from those values only; the
/// applicability record cannot smuggle in a different `:asof` or jurisdiction.
/// An in-memory certificate (the reasoner's own derivation, which `:why` and
/// `:explain` print and check before an identity is stamped) has no identity
/// to read: its record's session fields are the declared session input. That
/// path never reaches `:verify-cert`, which always deserializes a recorded
/// certificate.
fn declared_session(
    cert: &Certificate,
    recorded: &RuleApplicability,
) -> (Option<String>, Option<String>) {
    match &cert.environment {
        EnvironmentIdentity::Recorded(record) => (
            issue_anchor_as_of(cert),
            record.jurisdiction.as_deref().map(ToOwned::to_owned),
        ),
        EnvironmentIdentity::Unrecorded => (
            recorded.basis.session.as_of.as_ref().cloned(),
            recorded.basis.session.jurisdiction.as_ref().cloned(),
        ),
    }
}

/// The fallback date the applicability anchor rebuilds from.
///
/// For an exported certificate the fallback date is the issue record's own
/// value, not the applicability record's self-reported session date. A
/// `default`-source record was already checked to equal the session identity's
/// `as_of`; an `explicit` record carries its own date. A recorded certificate
/// without an issue record is rejected by [`validate_issues`], so an empty
/// list here never trusts the certificate's self-reported session date: it
/// reports no fallback date instead. Only the reasoner's in-memory
/// (`Unrecorded`) stage reaches the anchor through the applicability record.
fn issue_anchor_as_of(cert: &Certificate) -> Option<String> {
    cert.issues
        .first()
        .and_then(|issue| issue.as_of.as_ref().cloned())
}

/// Validate every recorded issue and its reference date.
///
/// The reference time is an assertion of the certificate: each issue must name
/// a proposition, carry a real `YYYY-MM-DD` date or an explicit null, and mark
/// where the date came from. An `explicit` issue must state a date; a `default`
/// issue inherits the session identity's `as_of`, so its value must match it
/// field for field. The issue proposition must be the root the certificate
/// proves. A stamped (`Recorded`) certificate always carries at least one issue
/// record; an empty list is rejected rather than read as "no issue". Only the
/// reasoner's in-memory (`Unrecorded`) stage, before the CLI stamps the queried
/// issue, skips this validation.
fn validate_issues(env: &Env, cert: &Certificate) -> Result<(), CheckError> {
    let EnvironmentIdentity::Recorded(record) = &cert.environment else {
        return Ok(());
    };
    if cert.issues.is_empty() {
        return Err(CheckError {
            node: None,
            message: "已盖章证书必须记录争点的引用时间：顶层 issues 为空".to_owned(),
        });
    }
    let root_proposition = cert
        .root
        .and_then(|id| cert.node_proposition(id).ok())
        .cloned();
    for (index, issue) in cert.issues.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 个争点：{message}", index + 1),
        };
        let proposition = Expr::from(&issue.proposition);
        kernel_check::check(env, &Ctx::new(), &proposition, &Expr::Sort(0))
            .map_err(|error| fail(format!("不是命题：{error}")))?;
        if let Some(date) = issue.as_of.as_ref() {
            std_deduce_kernel::meta::validate_date("争点 as_of", date).map_err(fail)?;
        }
        match issue.as_of_source {
            IssueAsOfSource::Explicit => {
                if issue.as_of.is_none() {
                    return Err(fail(
                        "标注为显式指定引用时间，但日期为空：显式争点必须给出 YYYY-MM-DD 基准日"
                            .to_owned(),
                    ));
                }
            }
            IssueAsOfSource::Default => {
                let issue_date = issue.as_of.as_ref().map(String::as_str);
                let session_date = record.as_of.as_deref();
                if issue_date != session_date {
                    return Err(fail(format!(
                        "争点引用时间继承会话默认值，但与环境记录的 as_of 不一致：争点为 `{}`，会话为 `{}`",
                        issue_date.unwrap_or("null"),
                        session_date.unwrap_or("null")
                    )));
                }
            }
        }
        if let Some(root) = &root_proposition {
            let root_expr = Expr::from(root);
            let issue_expr = Expr::from(&issue.proposition);
            if expression_key(&root_expr) != expression_key(&issue_expr) {
                return Err(fail("争点命题与证书根命题不一致".to_owned()));
            }
        }
    }
    Ok(())
}

/// Append the registered occurrence records of one proposition to the anchor,
/// deduplicating dates and places in first-seen order.
fn collect_occurrence_records(records: &[OccurrenceRecord], anchor: &mut ApplicabilityAnchor) {
    for (date, place) in records {
        match date {
            Some(date) => {
                if !anchor.event_dates.contains(date) {
                    anchor.event_dates.push(date.clone());
                }
            }
            None => anchor.missing_event_date = true,
        }
        match place {
            Some(place) => {
                if !anchor.event_places.contains(place) {
                    anchor.event_places.push(place.clone());
                }
            }
            None => anchor.missing_event_place = true,
        }
    }
}

/// The inherited event times/places of one conclusion, as the certificate
/// graph records them.
///
/// The reasoner unions the records of every firing `carry_occurrence` witness,
/// in certificate witness order and capped at
/// [`MAX_CERT_WITNESSES_PER_CONCLUSION`](crate::MAX_CERT_WITNESSES_PER_CONCLUSION).
/// This helper rebuilds the same set from the certificate's own nodes:
///
/// * a proposition the environment registers as a fact keeps that registration
///   (an asserted fact is evidence, not an inherited conclusion);
/// * otherwise every witness node of the proposition's `alternatives` group
///   contributes its premises' records when its rule declares
///   `carry_occurrence`, and nothing when it does not (propagation stops);
/// * a premise with neither a registration nor an inherited record marks the
///   event time/place missing, so known values never stand in for it.
///
/// A cycle in a hand-written certificate is cut by the visited set (the recorded
/// step then contributes nothing), which the comparison rejects rather than
/// admitting a self-supporting occurrence.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct OccurrenceSet {
    dates: Vec<String>,
    places: Vec<String>,
    missing_date: bool,
    missing_place: bool,
}

impl OccurrenceSet {
    /// Merge another set, keeping the first-seen order.
    fn merge(&mut self, other: &OccurrenceSet) {
        for date in &other.dates {
            if !self.dates.contains(date) {
                self.dates.push(date.clone());
            }
        }
        for place in &other.places {
            if !self.places.contains(place) {
                self.places.push(place.clone());
            }
        }
        self.missing_date |= other.missing_date;
        self.missing_place |= other.missing_place;
    }

    /// Append this set's known dates/places and missing flags to an anchor.
    fn add_to_anchor(&self, anchor: &mut ApplicabilityAnchor) {
        for date in &self.dates {
            if !anchor.event_dates.contains(date) {
                anchor.event_dates.push(date.clone());
            }
        }
        for place in &self.places {
            if !anchor.event_places.contains(place) {
                anchor.event_places.push(place.clone());
            }
        }
        anchor.missing_event_date |= self.missing_date;
        anchor.missing_event_place |= self.missing_place;
    }
}

/// Rebuild inherited occurrences from one certificate's proof graph.
struct CarriedOccurrences<'a> {
    env: &'a Env,
    cert: &'a Certificate,
    registered: &'a BTreeMap<String, Vec<OccurrenceRecord>>,
    /// Proposition key -> the group's witness node ids, in certificate order.
    groups: BTreeMap<String, Vec<NodeId>>,
}

impl<'a> CarriedOccurrences<'a> {
    fn new(
        env: &'a Env,
        cert: &'a Certificate,
        registered: &'a BTreeMap<String, Vec<OccurrenceRecord>>,
    ) -> Result<Self, String> {
        let mut groups = BTreeMap::new();
        for alternative in &cert.alternatives {
            let key = key(env, &Expr::from(&alternative.proposition))?;
            groups
                .entry(key)
                .or_insert_with(Vec::new)
                .extend(alternative.witnesses.iter().copied());
        }
        Ok(CarriedOccurrences {
            env,
            cert,
            registered,
            groups,
        })
    }

    /// The registered records of a key, as an occurrence set.
    fn registered_set(&self, key: &str) -> Option<OccurrenceSet> {
        let records = self.registered.get(key)?;
        let mut set = OccurrenceSet::default();
        for (date, place) in records {
            match date {
                Some(date) => {
                    if !set.dates.contains(date) {
                        set.dates.push(date.clone());
                    }
                }
                None => set.missing_date = true,
            }
            match place {
                Some(place) => {
                    if !set.places.contains(place) {
                        set.places.push(place.clone());
                    }
                }
                None => set.missing_place = true,
            }
        }
        Some(set)
    }

    /// The inherited occurrence of a proposition, or `None` when no
    /// `carry_occurrence` witness records one.
    fn of_key(
        &self,
        key: &str,
        fallback: Option<NodeId>,
        visited: &mut BTreeSet<String>,
    ) -> Result<Option<OccurrenceSet>, String> {
        if let Some(set) = self.registered_set(key) {
            return Ok(Some(set));
        }
        if !visited.insert(key.to_owned()) {
            return Ok(None);
        }
        let mut set: Option<OccurrenceSet> = None;
        if let Some(witnesses) = self.groups.get(key) {
            for node in witnesses {
                if let Some(contribution) = self.witness_contribution(*node, visited)? {
                    set.get_or_insert_with(OccurrenceSet::default)
                        .merge(&contribution);
                }
            }
        } else if let Some(node) = fallback {
            if let Some(contribution) = self.witness_contribution(node, visited)? {
                set.get_or_insert_with(OccurrenceSet::default)
                    .merge(&contribution);
            }
        }
        visited.remove(key);
        Ok(set)
    }

    /// One witness node's occurrence contribution: its premises' records when
    /// its rule declares `carry_occurrence`, otherwise nothing.
    fn witness_contribution(
        &self,
        node: NodeId,
        visited: &mut BTreeSet<String>,
    ) -> Result<Option<OccurrenceSet>, String> {
        let Some(Node::RuleApplication { rule, premises, .. }) = self.cert.nodes.get(node) else {
            return Ok(None);
        };
        let carries = self.env.get(rule).is_some_and(|declaration| {
            matches!(
                &declaration.kind,
                DeclKind::Rule(declared) if declared.carry_occurrence
            )
        });
        if !carries {
            return Ok(None);
        }
        let mut set = OccurrenceSet::default();
        for premise in premises {
            let Some(proposition) = node_prop(self.cert, &self.cert.nodes[*premise]) else {
                return Err(format!(
                    "规则 `{rule}` 的见证节点 {node} 的前提 {premise} 是缺口，不能充当适用性依据"
                ));
            };
            let premise_key = key(self.env, &Expr::from(proposition))?;
            match self.of_key(&premise_key, Some(*premise), visited)? {
                Some(inherited) => set.merge(&inherited),
                None => {
                    set.missing_date = true;
                    set.missing_place = true;
                }
            }
        }
        Ok(Some(set))
    }

    /// Add one referenced premise's occurrence to the anchor: the registration
    /// when there is one, otherwise the inherited set, otherwise a missing
    /// mark.
    fn add_premise(
        &self,
        key: &str,
        fallback: Option<NodeId>,
        anchor: &mut ApplicabilityAnchor,
        visited: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        match self.of_key(key, fallback, visited)? {
            Some(inherited) => inherited.add_to_anchor(anchor),
            None => {
                anchor.missing_event_date = true;
                anchor.missing_event_place = true;
            }
        }
        Ok(())
    }
}

/// Rebuild the anchor for one rule application from the propositions its
/// cited premises prove.
///
/// The occurrence record is looked up by the premise proposition's key, not
/// by whether the premise node is an assumption: the reasoner's occurrence
/// index contains the environment registrations, so a derived conclusion of
/// the same proposition carries the same event record. A derived conclusion
/// records an event record only when the rule that derived it declares
/// `carry_occurrence`; the checker rebuilds that set from the certificate's
/// `alternatives` table, so an inherited date the certificate records must be
/// reproducible from the recorded witnesses. Registered values are collected
/// first, as the reasoner does, so the order of the recorded dates/places
/// matches.
fn rule_applicability_expected(
    env: &Env,
    cert: &Certificate,
    premises: &[NodeId],
    occurrences: &BTreeMap<String, Vec<OccurrenceRecord>>,
    rule: &str,
    scope: &std_deduce_kernel::meta::Scope,
    session: (Option<String>, Option<String>),
) -> Result<RuleApplicability, String> {
    let (as_of, jurisdiction) = session;
    let mut anchor = ApplicabilityAnchor {
        as_of,
        jurisdiction,
        hierarchy: env.code_hierarchy(),
        ..ApplicabilityAnchor::default()
    };
    let carried = CarriedOccurrences::new(env, cert, occurrences)?;
    let mut pending: Vec<(String, NodeId)> = Vec::new();
    for premise in premises {
        let Some(proposition) = node_prop(cert, &cert.nodes[*premise]) else {
            return Err(format!(
                "规则 `{rule}` 的前提 {premise} 是缺口，不能充当适用性依据"
            ));
        };
        let premise_key = key(env, &Expr::from(proposition))?;
        match occurrences.get(&premise_key) {
            Some(records) => collect_occurrence_records(records, &mut anchor),
            None => pending.push((premise_key, *premise)),
        }
    }
    let mut visited = BTreeSet::new();
    for (premise_key, node) in pending {
        carried.add_premise(&premise_key, Some(node), &mut anchor, &mut visited)?;
    }
    Ok(crate::applicability::judge(scope, &anchor))
}

/// Validate one gap candidate's applicability record.
///
/// The candidate records the parameter bindings that produced it and the
/// premises it already holds. The checker re-instantiates the rule's premises,
/// verifies that the held and missing lists partition them in order, checks
/// that the instantiated conclusion is the gap proposition, and only then
/// rebuilds the anchor from the held propositions' environment occurrences.
/// The recorded dates are never read as input.
fn validate_candidate_applicability(
    env: &Env,
    cert: &Certificate,
    index: usize,
    proposition: &CertExpr,
    candidate: &crate::model::GapCandidate,
    occurrences: &BTreeMap<String, Vec<OccurrenceRecord>>,
    proved: &BTreeMap<String, Expr>,
) -> Result<(), String> {
    let rule = escape_control(&candidate.rule);
    let Some(declaration) = env.get(&candidate.rule) else {
        return Err(format!("缺口候选规则 `{rule}` 不存在于当前环境"));
    };
    let DeclKind::Rule(declared) = &declaration.kind else {
        return Err(format!("缺口候选 `{rule}` 不是规则"));
    };
    let place = format!("缺口节点的第 {} 个候选规则 `{rule}`", index + 1);
    let recorded = &candidate.applicability;

    // The candidate's recorded sources are the rule declaration's provenance,
    // compared field by field, the same as a fired rule application.
    compare_sources(&declared.sources, &candidate.sources, |message| {
        CheckError {
            node: None,
            message: format!("{place}的来源（sources）：{message}"),
        }
    })
    .map_err(|error| error.message)?;

    let mut binding: BTreeMap<&str, Expr> = BTreeMap::new();
    for entry in &candidate.bindings {
        if !declared
            .params
            .iter()
            .any(|(parameter, _)| parameter.as_ref() == entry.parameter)
        {
            return Err(format!(
                "{place}：绑定参数 `{}` 不是规则 `{rule}` 的参数",
                entry.parameter
            ));
        }
        if binding.contains_key(entry.parameter.as_str()) {
            return Err(format!("{place}：参数 `{}` 被重复绑定", entry.parameter));
        }
        let value = Expr::from(&entry.value);
        if !is_closed(&value) {
            return Err(format!(
                "{place}：参数 `{}` 的绑定值不是闭合项",
                entry.parameter
            ));
        }
        binding.insert(entry.parameter.as_str(), value);
    }
    // The candidate's branch/witness choices are structural: a choice is
    // accepted only for a compound premise whose kind matches, and a compound
    // premise without a choice is a premise the candidate does *not* hold (all
    // its branches are listed missing). Every choice is still checked against
    // the rule declaration here; a candidate cannot invent a branch.
    let selected = validate_premise_choices(
        env,
        &candidate.rule,
        declared,
        &candidate.choices,
        &binding,
        false,
    )?;
    let conclusion = close_pattern(&declared.open_conclusion(), &binding);
    if key(env, &conclusion)? != key(env, &Expr::from(proposition))? {
        return Err(format!(
            "{place}：绑定确立的实例结论是 `{}`，而缺口命题是 `{}`",
            print_expr(&conclusion),
            print_expr(&Expr::from(proposition))
        ));
    }

    // A candidate's guard records are re-judged from its own bindings, so the
    // display of a guard that did not hold (or could not be decided) is itself
    // checkable: flipping it, editing the expression or dropping a record
    // fails here instead of leaving an unverified explanation in the gap.
    validate_guard_records(
        env,
        &candidate.rule,
        declared,
        &binding,
        &candidate.guards,
        &place,
        GuardMode::Candidate,
    )?;

    // Merge the held and missing lists against the rule's premise order. A
    // plain premise may be in either list; a compound premise with a recorded
    // choice must be held at that branch/witness, and one without a choice must
    // list every branch as missing (an existential without a witness lists its
    // open body pattern). This keeps the two diagnostics honest: "all branches
    // missing" is not compressed into a lump-sum proposition.
    let mut held_index = 0usize;
    let mut missing_index = 0usize;
    // The branch labels the reasoner would have written for this candidate:
    // every failing disjunction contributes one label per written branch in
    // order; plain and existential missing propositions contribute `None`.
    let mut expected_labels: Vec<Option<usize>> = Vec::new();
    for (index, premise) in declared.premises.iter().enumerate() {
        match (&premise.kind, &selected[index]) {
            (PremiseKind::Plain(_), SelectedChoice::Plain) => {
                let expected = close_pattern(&declared.open_premise_plain(index), &binding);
                if candidate_item_matches(env, &candidate.held, held_index, &expected)? {
                    held_index += 1;
                } else if candidate_item_matches(env, &candidate.missing, missing_index, &expected)?
                {
                    missing_index += 1;
                    expected_labels.push(None);
                } else {
                    return Err(format!(
                        "{place}：规则的第 {} 个前提实例是 `{}`，但候选既未把它列为已持有，\
                         也未把它列为缺失",
                        index + 1,
                        print_expr(&expected)
                    ));
                }
            }
            (PremiseKind::Or(_), SelectedChoice::Branch(branch)) => {
                let expected = close_pattern(&declared.open_branch(index, *branch), &binding);
                if !candidate_item_matches(env, &candidate.held, held_index, &expected)? {
                    return Err(format!(
                        "{place}：规则的第 {} 个前提记录选择了第 {} 个析取分支，\
                         但已持有前提列表里没有该分支的实例 `{}`",
                        index + 1,
                        branch + 1,
                        print_expr(&expected)
                    ));
                }
                held_index += 1;
            }
            (PremiseKind::Or(branches), SelectedChoice::Plain) => {
                for branch in 0..branches.len() {
                    let expected = close_pattern(&declared.open_branch(index, branch), &binding);
                    if !candidate_item_matches(env, &candidate.missing, missing_index, &expected)? {
                        return Err(format!(
                            "{place}：规则的第 {} 个前提是析取且没有已选分支，\
                             缺失前提列表应在该位置列出第 {} 个分支 `{}`",
                            index + 1,
                            branch + 1,
                            print_expr(&expected)
                        ));
                    }
                    missing_index += 1;
                    expected_labels.push(Some(branch));
                }
            }
            (PremiseKind::Exists { binder, .. }, SelectedChoice::Witness(witness)) => {
                let body = close_pattern(&declared.open_exists_body(index), &binding);
                let expected =
                    substitute_pattern_constants(&body, &[(binder.clone(), witness.clone())]);
                if !candidate_item_matches(env, &candidate.held, held_index, &expected)? {
                    return Err(format!(
                        "{place}：规则的第 {} 个前提记录见证 `{}`，\
                         但已持有前提列表里没有该见证下的体 `{}`",
                        index + 1,
                        print_expr(witness),
                        print_expr(&expected)
                    ));
                }
                held_index += 1;
            }
            (PremiseKind::Exists { .. }, SelectedChoice::Plain) => {
                let expected = close_pattern(&declared.open_exists_body(index), &binding);
                if !candidate_item_matches(env, &candidate.missing, missing_index, &expected)? {
                    return Err(format!(
                        "{place}：规则的第 {} 个存在前提没有见证，\
                         缺失前提列表应列出它的体 `{}`",
                        index + 1,
                        print_expr(&expected)
                    ));
                }
                missing_index += 1;
                expected_labels.push(None);
            }
            (PremiseKind::Plain(_), _) => {
                return Err(format!(
                    "{place}：规则的第 {} 个前提是普通命题，不能记录选择",
                    index + 1
                ));
            }
            (PremiseKind::Or(_), SelectedChoice::Witness(_)) => {
                return Err(format!(
                    "{place}：规则的第 {} 个前提是析取，只能选择分支",
                    index + 1
                ));
            }
            (PremiseKind::Exists { .. }, SelectedChoice::Branch(_)) => {
                return Err(format!(
                    "{place}：规则的第 {} 个前提是存在量词，只能选择见证",
                    index + 1
                ));
            }
        }
    }
    if held_index != candidate.held.len() {
        return Err(format!(
            "{place}：已持有前提列表与规则前提不匹配（多出 {} 条）",
            candidate.held.len() - held_index
        ));
    }
    if missing_index != candidate.missing.len() {
        return Err(format!(
            "{place}：缺失前提列表与规则前提不匹配（多出 {} 条）",
            candidate.missing.len() - missing_index
        ));
    }
    // The branch labels must be exactly the ones the merge above implies,
    // including an empty list when no failing disjunctive branch is recorded:
    // clearing the labels of a candidate that does have missing branches must
    // not pass.
    if candidate.missing_branches != expected_labels {
        return Err(format!(
            "{place}：缺失前提的分支标注（missing_branches）与规则声明不一致（应为 {:?}，记录为 {:?}）",
            expected_labels, candidate.missing_branches
        ));
    }

    // The `blocked_by` set is recomputed from the rule's declared `unless`
    // conditions, closed by the candidate's bindings and matched against the
    // propositions the certificate proves or the environment registers. A
    // blocker the certificate drops, or one it invents, is rejected.
    let mut expected_blocked: BTreeSet<String> = BTreeSet::new();
    for unless in &declared.unlesses {
        let closed = close_pattern(&declared.open_unless_text(unless), &binding);
        if proved_contains(env, proved, &closed)? {
            expected_blocked.insert(key(env, &closed)?);
        }
    }
    let mut recorded_blocked: BTreeSet<String> = BTreeSet::new();
    for blocker in &candidate.blocked_by {
        recorded_blocked.insert(key(env, &Expr::from(blocker))?);
    }
    if expected_blocked != recorded_blocked {
        return Err(format!(
            "{place}：阻断条件集合（blocked_by）与重算结果不一致（重算为 {} 条，记录为 {} 条）",
            expected_blocked.len(),
            recorded_blocked.len()
        ));
    }

    let (as_of, jurisdiction) = declared_session(cert, recorded);
    let mut anchor = ApplicabilityAnchor {
        as_of,
        jurisdiction,
        hierarchy: env.code_hierarchy(),
        ..ApplicabilityAnchor::default()
    };
    // Registered occurrences are collected first, then inherited ones, in the
    // same order as the reasoner's anchor: a held premise derived by a
    // `carry_occurrence` rule contributes the set its recorded witnesses
    // carry.
    let carried = CarriedOccurrences::new(env, cert, occurrences)?;
    let mut pending: Vec<String> = Vec::new();
    for held in &candidate.held {
        let held_key = key(env, &Expr::from(held))?;
        match occurrences.get(&held_key) {
            Some(records) => collect_occurrence_records(records, &mut anchor),
            None => pending.push(held_key),
        }
    }
    let mut visited = BTreeSet::new();
    for held_key in pending {
        carried.add_premise(&held_key, None, &mut anchor, &mut visited)?;
    }
    let expected = crate::applicability::judge(&declaration.scope, &anchor);
    compare_applicability_record(&place, recorded, &expected)
}

/// Validate the universal-fact candidates a gap lists.
///
/// Each candidate names a declaration that really exists in the environment,
/// asserts a proposition and seeds a derivation. Its bindings, when present,
/// match the declaration's named binders by name, every value is closed, and
/// when the bindings cover every binder the kernel checks each value against
/// its domain and the instantiated body is a closed proposition. A candidate
/// the reasoner refused because the match left a binder open records an empty
/// binding list, which is accepted; an invented axiom name, a duplicated or
/// misnamed binder, or an open value is rejected. A refused candidate whose
/// body does not unify with the gap proposition still records its own `problem`
/// text, so its conclusion is not required to match the gap proposition here.
fn validate_gap_axiom_candidates(
    env: &Env,
    id: NodeId,
    candidates: &[crate::model::GapAxiomCandidate],
) -> Result<(), CheckError> {
    for (index, candidate) in candidates.iter().enumerate() {
        let place = format!(
            "缺口节点 {id} 的第 {} 个公理候选 `{}`",
            index + 1,
            escape_control(&candidate.axiom)
        );
        let Some(decl) = env.get(&candidate.axiom) else {
            return Err(CheckError::at(
                id,
                format!("{place}：该公理不存在于当前环境"),
            ));
        };
        let DeclKind::Fact { identity } = &decl.kind else {
            return Err(CheckError::at(
                id,
                format!("{place}：不是断言命题的事实声明"),
            ));
        };
        if !identity.seeds_derivation() {
            return Err(CheckError::at(
                id,
                format!(
                    "{place}：登记为「{}」，断言的是对方的主张，不能作为公理候选",
                    identity.label_zh()
                ),
            ));
        }
        let Some((variables, body)) = named_binders(env, &decl.ty)
            .map_err(|error| CheckError::at(id, format!("{place}：无法解析类型：{error}")))?
        else {
            return Err(CheckError::at(
                id,
                format!("{place}：类型不是带命名绑定变量的全称命题"),
            ));
        };
        if candidate.bindings.len() > variables.len() {
            return Err(CheckError::at(
                id,
                format!(
                    "{place}：有 {} 个绑定变量，记录了 {} 个绑定",
                    variables.len(),
                    candidate.bindings.len()
                ),
            ));
        }
        let mut values: Vec<Option<Expr>> = vec![None; variables.len()];
        for entry in &candidate.bindings {
            let Some(position) = variables
                .iter()
                .position(|variable| variable.as_ref() == entry.parameter)
            else {
                return Err(CheckError::at(
                    id,
                    format!(
                        "{place}：绑定参数 `{}` 不是该公理的绑定变量",
                        entry.parameter
                    ),
                ));
            };
            if values[position].is_some() {
                return Err(CheckError::at(
                    id,
                    format!("{place}：绑定变量 `{}` 被重复绑定", entry.parameter),
                ));
            }
            let value = Expr::from(&entry.value);
            if !is_closed(&value) {
                return Err(CheckError::at(
                    id,
                    format!("{place}：绑定变量 `{}` 的取值不是闭合项", entry.parameter),
                ));
            }
            values[position] = Some(value);
        }
        // A refused trial that could not cover every binder records an empty
        // binding list; a complete binding list is kernel-checked the same
        // way an `axiom_instance` node would be.
        if let Some(ordered) = values.into_iter().collect::<Option<Vec<Expr>>>() {
            let applied = Expr::apps(Expr::constant(&candidate.axiom), ordered.iter().cloned());
            let expected = instantiate_telescope(&body, &ordered);
            kernel_check::check(env, &Ctx::new(), &applied, &expected).map_err(|error| {
                CheckError::at(id, format!("{place}：绑定值不满足公理的参数类型：{error}"))
            })?;
            if !is_closed(&expected) {
                return Err(CheckError::at(
                    id,
                    format!("{place}：实例化后的结论不是闭合命题（绑定不足或发生变量捕获）"),
                ));
            }
        }
    }
    Ok(())
}

/// How strictly a rule instance's guard records are judged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardMode {
    /// A rule application that fired: every guard must be recorded, decided
    /// and true.
    Fired,
    /// A gap candidate: a guard whose parameter the candidate's bindings leave
    /// open is recorded as undecided (`holds: null`); every other record must
    /// match the recomputed verdict exactly.
    Candidate,
}

/// Rebuild and re-evaluate every guard of one rule instance.
///
/// The three recorded pieces are each checked against an independent
/// reconstruction:
///
/// * `expression` must be the environment rule's declared guard with its
///   parameters opened (`open_guard`), compared structurally, so an edited
///   guard is refused;
/// * `instance` must be that guard closed by the certificate's own bindings,
///   compared structurally, so changing an operand or an operator is refused;
/// * `holds` must be what the kernel's arithmetic evaluation of the instance
///   yields (`True` or `False`), so flipping the recorded boolean is refused.
///
/// The number of records must equal the number of declared guards and their
/// `index` fields must be the declaration order, so dropping a record, reordering
/// them or inventing an extra one is refused. Unlike an `unless`, a guard is an
/// instance condition: a `false` guard means the instance does not fire, and a
/// guard that cannot be decided is an error, never `false`.
fn validate_guard_records(
    env: &Env,
    rule: &str,
    declared: &RuleDecl,
    binding: &BTreeMap<&str, Expr>,
    records: &[GuardRecord],
    place: &str,
    mode: GuardMode,
) -> Result<(), String> {
    if records.len() != declared.guards.len() {
        return Err(format!(
            "{place}：规则 `{rule}` 声明了 {declared_count} 条守卫，证书记录了 {recorded} 条；\
             守卫判定必须逐条记录，不能缺少、删掉或凭空添加",
            rule = escape_control(rule),
            declared_count = declared.guards.len(),
            recorded = records.len()
        ));
    }
    for (position, record) in records.iter().enumerate() {
        if record.index != position {
            return Err(format!(
                "{place}：第 {} 条守卫记录的序号是 {}；守卫记录必须按声明顺序逐条记录",
                position + 1,
                record.index
            ));
        }
        let expected_expression = declared.open_guard(position);
        let recorded_expression = Expr::from(&record.expression);
        if expression_key(&recorded_expression) != expression_key(&expected_expression) {
            return Err(format!(
                "{place}：第 {} 条守卫的声明形式记录为 `{}`，而环境规则声明的是 `{}`",
                position + 1,
                print_expr(&recorded_expression),
                print_expr(&expected_expression)
            ));
        }
        let expected_instance = close_pattern(&declared.open_guard(position), binding);
        let recorded_instance = Expr::from(&record.instance);
        if expression_key(&recorded_instance) != expression_key(&expected_instance) {
            return Err(format!(
                "{place}：第 {} 条守卫按绑定得到的形态是 `{}`，而证书记录的是 `{}`",
                position + 1,
                print_expr(&expected_instance),
                print_expr(&recorded_instance)
            ));
        }
        // The comparison is evaluated by the kernel here, from the rebuilt
        // instance. An overflow keeps its own diagnostic; a comparison that
        // stays neutral (a guard parameter the bindings leave open) has no
        // truth value and is never read as `false`.
        let evaluated = evaluate_arithmetic(env, &expected_instance).map_err(|error| {
            format!(
                "{place}：第 {} 条守卫无法重算：{error}（守卫形态是「{}」）",
                position + 1,
                print_expr(&expected_instance)
            )
        })?;
        let expected = std_deduce_kernel::builtin::truth_value(&evaluated);
        match (mode, expected) {
            (GuardMode::Fired, None) => {
                return Err(format!(
                    "{place}：第 {} 条守卫「{}」无法判定成布尔（求值结果是「{}」）；\
                     触发中的实例必须判定每条守卫",
                    position + 1,
                    print_expr(&expected_instance),
                    print_expr(&evaluated)
                ));
            }
            (GuardMode::Fired, Some(false)) => {
                return Err(format!(
                    "{place}：第 {} 条守卫「{}」不成立；守卫不成立的实例不触发",
                    position + 1,
                    print_expr(&expected_instance)
                ));
            }
            _ => {}
        }
        let recorded_value = record.holds.as_ref().copied();
        if recorded_value != expected {
            return Err(format!(
                "{place}：第 {} 条守卫「{}」记录的是 {}，而重算结果是 {}",
                position + 1,
                print_expr(&expected_instance),
                guard_value_text(recorded_value),
                guard_value_text(expected)
            ));
        }
    }
    Ok(())
}

/// A guard's recorded/recomputed truth value as a diagnostic word.
fn guard_value_text(value: Option<bool>) -> &'static str {
    match value {
        Some(true) => "成立（true）",
        Some(false) => "不成立（false）",
        None => "无法判定（null）",
    }
}

/// Compare a rule application's applicability record, reporting the node and
/// the first differing field.
fn compare_applicability(
    node: NodeId,
    recorded: &RuleApplicability,
    expected: &RuleApplicability,
) -> Result<(), CheckError> {
    let place = "适用性记录".to_owned();
    compare_applicability_record(&place, recorded, expected)
        .map_err(|message| CheckError::at(node, message))
}

fn compare_applicability_record(
    place: &str,
    recorded: &RuleApplicability,
    expected: &RuleApplicability,
) -> Result<(), String> {
    if recorded.verdict != expected.verdict {
        // A hierarchy declaration is what turns a prefix-looking code pair
        // into a comparable one. When the recorded verdict used such a
        // declaration and the current environment no longer has it, say so
        // explicitly: the record's basis depends on a declaration that is gone,
        // not merely on different input values.
        let hint = match expected.reason() {
            Some(reason)
                if matches!(
                    reason.detail,
                    ApplicabilityReasonKind::IncomparableCode { .. }
                ) =>
            {
                "；记录的依据依赖当前环境未声明的层级：`territory` / `jurisdiction` 的 \
                 上下位必须用 `<维度> <子代码> within <父代码>` 显式声明，当前环境缺少该声明"
            }
            _ => "",
        };
        return Err(format!(
            "{place}的判定为 `{}`，按声明的输入与环境范围重算为 `{}`{hint}",
            recorded.verdict.keyword(),
            expected.verdict.keyword()
        ));
    }

    match (recorded.reason(), expected.reason()) {
        (None, None) => {}
        (Some(recorded), Some(expected)) => {
            if recorded.detail != expected.detail {
                return Err(format!(
                    "{place}的原因与重算不一致：证书代码 `{}`、说明「{}」；\
                     重算代码 `{}`、说明「{}」",
                    recorded.code(),
                    recorded.text,
                    expected.code(),
                    expected.text
                ));
            }
            if recorded.text != expected.text {
                return Err(format!(
                    "{place}的原因说明「{}」与重算的「{}」不同",
                    recorded.text, expected.text
                ));
            }
        }
        (Some(recorded), None) => {
            return Err(format!(
                "{place}记录了原因 `{}`，但重算的判定为适用，不应有原因",
                recorded.code()
            ));
        }
        (None, Some(expected)) => {
            return Err(format!(
                "{place}缺少原因，但重算给出了原因代码 `{}`（说明「{}」）",
                expected.code(),
                expected.text
            ));
        }
    }

    compare_scope(place, &recorded.basis.scope, &expected.basis.scope)?;
    compare_session(place, &recorded.basis.session, &expected.basis.session)?;
    if recorded.basis.missing_event_date != expected.basis.missing_event_date {
        return Err(format!(
            "{place}的 `missing_event_date` 为 {}，按引用的前提事实重算为 {}",
            recorded.basis.missing_event_date, expected.basis.missing_event_date
        ));
    }
    if recorded.basis.missing_event_place != expected.basis.missing_event_place {
        return Err(format!(
            "{place}的 `missing_event_place` 为 {}，按引用的前提事实重算为 {}",
            recorded.basis.missing_event_place, expected.basis.missing_event_place
        ));
    }
    compare_dates(place, &recorded.basis.dates, &expected.basis.dates)?;
    compare_places(place, &recorded.basis.places, &expected.basis.places)?;
    Ok(())
}

fn compare_scope(
    place: &str,
    recorded: &ScopeEvidence,
    expected: &ScopeEvidence,
) -> Result<(), String> {
    for (field, same) in [
        (
            "effective_from",
            recorded.effective_from == expected.effective_from,
        ),
        (
            "effective_to",
            recorded.effective_to == expected.effective_to,
        ),
        (
            "jurisdiction",
            recorded.jurisdiction == expected.jurisdiction,
        ),
        ("territory", recorded.territory == expected.territory),
        (
            "effective_from_origin",
            recorded.effective_from_origin == expected.effective_from_origin,
        ),
        (
            "effective_to_origin",
            recorded.effective_to_origin == expected.effective_to_origin,
        ),
        (
            "jurisdiction_origin",
            recorded.jurisdiction_origin == expected.jurisdiction_origin,
        ),
        (
            "territory_origin",
            recorded.territory_origin == expected.territory_origin,
        ),
    ] {
        if !same {
            return Err(format!(
                "{place}的规则范围字段 `{field}` 与当前环境声明的规则范围不一致"
            ));
        }
    }
    Ok(())
}

fn compare_session(
    place: &str,
    recorded: &SessionEvidence,
    expected: &SessionEvidence,
) -> Result<(), String> {
    if recorded.as_of != expected.as_of {
        return Err(format!(
            "{place}的会话兜底 `as_of` 为 {}，按证书声明的会话值与前提事实重算为 {}",
            explicit_text(&recorded.as_of),
            explicit_text(&expected.as_of)
        ));
    }
    if recorded.jurisdiction != expected.jurisdiction {
        return Err(format!(
            "{place}的会话管辖为 {}，按证书声明的会话值重算为 {}",
            explicit_text(&recorded.jurisdiction),
            explicit_text(&expected.jurisdiction)
        ));
    }
    Ok(())
}

fn explicit_text(value: &Explicit<String>) -> String {
    match value.as_ref() {
        Some(value) => format!("`{}`", escape_control(value)),
        None => "null".to_owned(),
    }
}

fn compare_dates(
    place: &str,
    recorded: &[DatedEvidence],
    expected: &[DatedEvidence],
) -> Result<(), String> {
    if recorded.len() != expected.len() {
        return Err(format!(
            "{place}记录了 {} 个事件时间，按引用的前提事实重算为 {} 个",
            recorded.len(),
            expected.len()
        ));
    }
    for (index, (recorded, expected)) in recorded.iter().zip(expected.iter()).enumerate() {
        if recorded.date != expected.date {
            return Err(format!(
                "{place}的 `dates[{index}].date` 为 `{}`，重算为 `{}`",
                escape_control(&recorded.date),
                escape_control(&expected.date)
            ));
        }
        if recorded.query_date_fallback != expected.query_date_fallback {
            return Err(format!(
                "{place}的 `dates[{index}].query_date_fallback` 为 {}，重算为 {}",
                recorded.query_date_fallback, expected.query_date_fallback
            ));
        }
        if recorded.covered != expected.covered {
            return Err(format!(
                "{place}的 `dates[{index}].covered` 为 {}，重算为 {}",
                recorded.covered, expected.covered
            ));
        }
    }
    Ok(())
}

fn compare_places(
    place: &str,
    recorded: &[PlaceEvidence],
    expected: &[PlaceEvidence],
) -> Result<(), String> {
    if recorded.len() != expected.len() {
        return Err(format!(
            "{place}记录了 {} 个事件地点，按引用的前提事实重算为 {} 个",
            recorded.len(),
            expected.len()
        ));
    }
    for (index, (recorded, expected)) in recorded.iter().zip(expected.iter()).enumerate() {
        if recorded.place != expected.place {
            return Err(format!(
                "{place}的 `places[{index}].place` 为 `{}`，重算为 `{}`",
                escape_control(&recorded.place),
                escape_control(&expected.place)
            ));
        }
        if recorded.covered != expected.covered {
            return Err(format!(
                "{place}的 `places[{index}].covered` 与重算不一致：证书为 {}，重算为 {}",
                coverage_text(recorded.covered),
                coverage_text(expected.covered)
            ));
        }
    }
    Ok(())
}

fn coverage_text(covered: Option<bool>) -> String {
    match covered {
        Some(true) => "覆盖".to_owned(),
        Some(false) => "不覆盖".to_owned(),
        None => "层级未声明".to_owned(),
    }
}

/// Validate the certificate's interpretation table against the environment.
///
/// The certificate lists the interpretations the derivation enabled. Each entry must
/// name an environment declaration of kind `Interpretation`, whose `from` and
/// `to` are kernel-equivalent to the recorded ones, whose direction and
/// sources agree field by field, and the table must be sorted by `id` with no
/// duplicate. A missing entry is a refusal, never a silent downgrade: the
/// proof's interpretation step would lose its licence.
fn validate_interpretations(env: &Env, cert: &Certificate) -> Result<(), CheckError> {
    for pair in cert.interpretations.windows(2) {
        if pair[0].id >= pair[1].id {
            return Err(CheckError {
                node: None,
                message: format!(
                    "证书的解释表必须按 id 严格排序且不能重复：`{}` 与 `{}` 顺序不符",
                    pair[0].id, pair[1].id
                ),
            });
        }
    }
    for (index, entry) in cert.interpretations.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 条解释 `{}`：{message}", index + 1, entry.id),
        };
        let Some(decl) = env.get(&entry.id) else {
            return Err(fail("当前环境没有声明这个解释".to_owned()));
        };
        let DeclKind::Interpretation(declared) = &decl.kind else {
            return Err(fail("环境中的同名声明不是解释".to_owned()));
        };
        let from = Expr::from(&entry.from);
        let same_from = convertible(env, &Ctx::new(), &from, &declared.from)
            .map_err(|error| fail(format!("无法判定 from 是否与环境的解释声明等价：{error}")))?;
        if !same_from {
            return Err(fail(format!(
                "证书的 from 是 `{}`，环境声明的 from 是 `{}`，两者在内核下不等价",
                print_expr(&from),
                print_expr(&declared.from)
            )));
        }
        let to = Expr::from(&entry.to);
        let same_to = convertible(env, &Ctx::new(), &to, &declared.to)
            .map_err(|error| fail(format!("无法判定 to 是否与环境的解释声明等价：{error}")))?;
        if !same_to {
            return Err(fail(format!(
                "证书的 to 是 `{}`，环境声明的 to 是 `{}`，两者在内核下不等价",
                print_expr(&to),
                print_expr(&declared.to)
            )));
        }
        if InterpretationDirection::from(&declared.direction) != entry.direction {
            return Err(fail(format!(
                "证书的方向是 `{}`，环境声明的方向是 `{}`",
                entry.direction.keyword(),
                InterpretationDirection::from(&declared.direction).keyword()
            )));
        }
        compare_sources(&declared.sources, &entry.sources, fail)?;
    }

    // Every listed interpretation must be referenced by an application node
    // or by a conflict witness, and two listed interpretations may not license
    // kernel-equivalent conclusions: the reasoner refuses to enable such a
    // pair, so a certificate that lists both was not produced by it.
    let mut referenced = BTreeSet::new();
    for node in &cert.nodes {
        if let Node::InterpretationApplication { interpretation, .. } = node {
            referenced.insert(*interpretation);
        }
    }
    for conflict in &cert.conflicts {
        for provenance in [&conflict.left_by, &conflict.right_by] {
            if let Provenance::Interpretation { interpretation } = provenance {
                referenced.insert(*interpretation);
            }
        }
    }
    for index in &referenced {
        if *index >= cert.interpretations.len() {
            return Err(CheckError {
                node: None,
                message: format!(
                    "解释应用或冲突见证引用了不存在的解释 {index}：证书只有 {} 条解释",
                    cert.interpretations.len()
                ),
            });
        }
    }
    for index in 0..cert.interpretations.len() {
        if !referenced.contains(&index) {
            return Err(CheckError {
                node: None,
                message: format!(
                    "第 {} 条解释 `{}` 没有被任何解释应用节点或冲突见证引用；\
                     证书只列本次启用且被引用的解释",
                    index + 1,
                    cert.interpretations[index].id
                ),
            });
        }
    }
    for left in 0..cert.interpretations.len() {
        for right in (left + 1)..cert.interpretations.len() {
            let same = convertible(
                env,
                &Ctx::new(),
                &Expr::from(&cert.interpretations[left].to),
                &Expr::from(&cert.interpretations[right].to),
            )
            .map_err(|error| CheckError {
                node: None,
                message: format!("无法判定两条解释的 to 是否等价：{error}"),
            })?;
            if same {
                return Err(CheckError {
                    node: None,
                    message: format!(
                        "解释 `{}` 与 `{}` 的 to 在内核下等价，不能同时启用",
                        cert.interpretations[left].id, cert.interpretations[right].id
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Compare a certificate's recorded sources with an environment declaration's
/// sources, field by field.
///
/// This is the one comparison used for every certificate record whose sources
/// claim to be a declaration's provenance (an interpretation table entry and an
/// `axiom_instance` node). A source is a citation, not free text: the reasoner
/// copies the declaration's sources verbatim, so a certificate that names a
/// different article, quote, version, jurisdiction or any other field is
/// rejected. The length is compared first, so a certificate cannot add a source
/// the declaration does not have, or drop one it does have, while keeping the
/// rest plausible. Every differing field is named with both values; `fail`
/// attaches the node or table entry the comparison belongs to.
fn compare_sources(
    expected: &[std_deduce_kernel::env::SourceRef],
    actual: &[Source],
    fail: impl Fn(String) -> CheckError,
) -> Result<(), CheckError> {
    if actual.len() != expected.len() {
        return Err(fail(format!(
            "证书记录了 {} 条来源，环境声明有 {} 条",
            actual.len(),
            expected.len()
        )));
    }
    for (index, source) in actual.iter().enumerate() {
        let differences = source_differences(&expected[index], source);
        if !differences.is_empty() {
            return Err(fail(format!(
                "第 {} 条来源与环境中声明不一致：{}",
                index + 1,
                differences.join("；")
            )));
        }
    }
    Ok(())
}

/// The fields on which a certificate source differs from the declaration.
///
/// Each entry names the field and shows both values, so a hand-edited citation
/// is reported on its own terms rather than as a generic inequality. The
/// comparison uses the kernel's field names and the certificate-to-kernel
/// conversion, so it cannot drift from the ledger's own `SourceRef`.
fn source_differences(
    expected: &std_deduce_kernel::env::SourceRef,
    actual: &Source,
) -> Vec<String> {
    let actual = std_deduce_kernel::env::SourceRef::from(actual);
    let mut differences = Vec::new();
    push_source_field(&mut differences, "文本", &expected.text, &actual.text);
    push_source_field(&mut differences, "条号", &expected.locator, &actual.locator);
    push_source_field(&mut differences, "版本", &expected.version, &actual.version);
    if expected.effective != actual.effective {
        differences.push(format!(
            "「生效」证书是 {}，环境是 {}",
            effective_text(&actual.effective),
            effective_text(&expected.effective)
        ));
    }
    push_source_field(&mut differences, "备注", &expected.note, &actual.note);
    push_source_field(&mut differences, "引文", &expected.quote, &actual.quote);
    push_source_field(&mut differences, "链接", &expected.url, &actual.url);
    push_source_field(
        &mut differences,
        "管辖",
        &expected.jurisdiction,
        &actual.jurisdiction,
    );
    push_source_field(
        &mut differences,
        "抓取时间",
        &expected.retrieved_at,
        &actual.retrieved_at,
    );
    push_source_field(&mut differences, "哈希", &expected.hash, &actual.hash);
    differences
}

/// Record one differing source field, naming the field and both values.
fn push_source_field(differences: &mut Vec<String>, label: &str, expected: &str, actual: &str) {
    if expected != actual {
        differences.push(format!(
            "「{}」证书是 `{}`，环境是 `{}`",
            label,
            escape_control(actual),
            escape_control(expected)
        ));
    }
}

/// Render an optional effective date in a source difference.
fn effective_text(value: &Option<String>) -> String {
    match value {
        Some(value) => format!("`{}`", escape_control(value)),
        None => "未记录".to_owned(),
    }
}

/// Recompute the certificate's `open_concept` obligation and compare it with
/// what the certificate records.
///
/// An `open` marker says a predicate such as 「重大」 needs a human judgement.
/// A rule step that concludes it, a universal instance of it, or a root that is
/// itself such a predicate therefore cannot be certified as an unconditional
/// proof. The obligation is derived data, not a free-text note:
/// [`crate::open::dependency`] rebuilds it from the environment's markers and
/// the proof graph reachable from the root, and this check requires exactly that
/// obligation. Deleting it makes the open concept look proved; adding one to an
/// unrelated conclusion would be just as dishonest. Both are rejected.
///
/// An interpretation application that licenses the open concept is exempt in
/// the same recomputation: the sourced interpretation is the human reading, so
/// no obligation is expected for that node. Dropping the application node from
/// a certificate puts the obligation back, because the exemption is keyed on the
/// evidence on the proof graph, not on a flag.
fn validate_open_concept_obligations(env: &Env, cert: &Certificate) -> Result<(), CheckError> {
    let expected = crate::open::dependency(env, cert)
        .map_err(|message| CheckError {
            node: None,
            message,
        })?
        .map(|dependency| dependency.obligation());
    let recorded: Vec<&OpenObligation> = cert
        .open_obligations
        .iter()
        .filter(|obligation| obligation.kind == ObligationKind::OpenConcept)
        .collect();
    let Some(expected) = expected else {
        if recorded.is_empty() {
            return Ok(());
        }
        return Err(CheckError {
            node: None,
            message: format!(
                "证书记录了开放概念义务 `{}`，但按当前环境的 open 标记与证明节点重算，\
                 根推导不依赖任何开放概念：开放概念义务不能手工添加",
                escape_control(&recorded[0].id)
            ),
        });
    };
    match recorded.as_slice() {
        [] => Err(CheckError {
            node: None,
            message: format!(
                "根推导依赖开放概念，但证书没有记录开放概念义务（应为：{}）；\
                 删掉该义务会把带开放概念的结论伪装成无保留的证明",
                expected.description
            ),
        }),
        [only] if *only == &expected => Ok(()),
        [only] => Err(CheckError {
            node: None,
            message: format!(
                "证书记录的开放概念义务与按环境与节点重算的结果不一致：\
                 id、描述与节点必须逐字段相同（记录：id `{}`，节点 {:?}，描述「{}」；\
                 重算：id `{}`，节点 {:?}，描述「{}」）",
                escape_control(&only.id),
                only.nodes,
                escape_control(&only.description),
                escape_control(&expected.id),
                expected.nodes,
                expected.description
            ),
        }),
        many => Err(CheckError {
            node: None,
            message: format!(
                "证书记录了 {} 条开放概念义务：一条根推导只能记录一条（{}）",
                many.len(),
                expected.description
            ),
        }),
    }
}

/// Recompute the certificate's non-`open_concept` obligations and compare
/// them with what the certificate records.
///
/// A `missing_premise` obligation follows one-to-one from the gap nodes: one
/// per gap, id `gap-{node}`, nodes `[node]`. An `unresolved_conflict`
/// obligation follows one-to-one from the unresolved conflicts: one per
/// unresolved conflict, id `conflict-{index}`, nodes empty. A
/// `needs_human_determination` obligation is accepted only for the
/// case-local-extension marker, and every node it lists must be a rule
/// application. A `missing_source` or `other` obligation, or a
/// `needs_human_determination` obligation under any other id, describes an
/// item the checker cannot recompute from the certificate alone; such a
/// record is refused rather than trusted as `requires_human`.
fn validate_obligation_kinds(cert: &Certificate) -> Result<(), CheckError> {
    let mut expected_premise: BTreeMap<String, Vec<NodeId>> = BTreeMap::new();
    for (id, node) in cert.nodes.iter().enumerate() {
        if matches!(node, Node::Gap { .. }) {
            expected_premise.insert(format!("gap-{id}"), vec![id]);
        }
    }
    let mut expected_unresolved: BTreeMap<String, Vec<NodeId>> = BTreeMap::new();
    for (index, conflict) in cert.conflicts.iter().enumerate() {
        if matches!(conflict.resolution, Resolution::Unresolved { .. }) {
            expected_unresolved.insert(format!("conflict-{index}"), Vec::new());
        }
    }

    let mut recorded_premise: BTreeMap<String, Vec<NodeId>> = BTreeMap::new();
    let mut recorded_unresolved: BTreeMap<String, Vec<NodeId>> = BTreeMap::new();

    for obligation in &cert.open_obligations {
        match obligation.kind {
            ObligationKind::OpenConcept => {
                // Validated by `validate_open_concept_obligations`.
            }
            ObligationKind::MissingPremise => {
                recorded_premise.insert(obligation.id.clone(), obligation.nodes.clone());
            }
            ObligationKind::UnresolvedConflict => {
                recorded_unresolved.insert(obligation.id.clone(), obligation.nodes.clone());
            }
            ObligationKind::NeedsHumanDetermination => {
                if obligation.id != crate::LOCAL_EXTENSION_OBLIGATION_ID {
                    return Err(CheckError {
                        node: None,
                        message: format!(
                            "义务 `{}`：`needs_human_determination` 只允许用于案件本地扩展标记；\
                             其他需人判断事项无法由证书与环境重算，不能仅凭该标记通过校验",
                            escape_control(&obligation.id)
                        ),
                    });
                }
                for node in &obligation.nodes {
                    let Some(recorded) = cert.nodes.get(*node) else {
                        return Err(CheckError::at(
                            *node,
                            format!("本地扩展义务引用了不存在的节点 {node}"),
                        ));
                    };
                    if !matches!(recorded, Node::RuleApplication { .. }) {
                        return Err(CheckError::at(
                            *node,
                            format!("本地扩展义务列出的节点 {node} 不是规则应用节点"),
                        ));
                    }
                }
            }
            ObligationKind::MissingSource | ObligationKind::Other => {
                return Err(CheckError {
                    node: None,
                    message: format!(
                        "义务 `{}`：类型 `{:?}` 无法由环境与证书节点重算，\
                         不能作为可通过校验的证书义务",
                        escape_control(&obligation.id),
                        obligation.kind
                    ),
                });
            }
        }
    }

    compare_obligation_set("缺少前提", &expected_premise, &recorded_premise)?;
    compare_obligation_set("冲突未决", &expected_unresolved, &recorded_unresolved)?;
    Ok(())
}

/// Compare one recomputed obligation set with the recorded one: the ids and
/// their node lists must match bijectively.
fn compare_obligation_set(
    label: &str,
    expected: &BTreeMap<String, Vec<NodeId>>,
    recorded: &BTreeMap<String, Vec<NodeId>>,
) -> Result<(), CheckError> {
    for id in expected.keys() {
        if !recorded.contains_key(id) {
            return Err(CheckError {
                node: None,
                message: format!(
                    "证书缺少{label}义务 `{id}`：按证书节点与冲突记录重算应有该义务；删掉义务会把未决事项伪装成已解决"
                ),
            });
        }
    }
    for (id, nodes) in recorded {
        let Some(expected_nodes) = expected.get(id) else {
            return Err(CheckError {
                node: None,
                message: format!("证书记录了重算不产生的{label}义务 `{id}`：义务不能手工添加"),
            });
        };
        if expected_nodes != nodes {
            return Err(CheckError {
                node: None,
                message: format!(
                    "{label}义务 `{id}` 的节点列表与重算结果不一致（记录 {:?}，重算 {:?}）",
                    nodes, expected_nodes
                ),
            });
        }
    }
    Ok(())
}

/// One environment fact, with the normalized proposition and its comparison key.
struct EnvironmentFact {
    name: String,
    proposition: Expr,
    key: String,
    identity: std_deduce_kernel::FactIdentity,
    /// The `occurred_at` the declaration records, if any.
    occurred_at: Option<String>,
    /// The `occurred_in` the declaration records, if any.
    occurred_in: Option<String>,
    /// The declaration's provenance sources, compared field by field with the
    /// assumption's recorded `sources` when the proposition matches.
    sources: Vec<std_deduce_kernel::env::SourceRef>,
}

/// Every environment declaration that registers a proposition as a fact.
///
/// `Env::insert` already refuses a `Fact` whose declared type is not a
/// proposition; the sort is checked again here because a directly built
/// ledger is part of the checker's input too. A disputed fact is included:
/// it is a registration of who says what, and the certificate must not write
/// a different identity for the same proposition.
fn environment_facts(env: &Env) -> Result<Vec<EnvironmentFact>, CheckError> {
    let mut facts = Vec::new();
    for decl in env.iter() {
        let DeclKind::Fact { identity } = &decl.kind else {
            continue;
        };
        let declared_sort = kernel_check::infer(env, &Ctx::new(), &decl.ty)
            .and_then(|ty| normalize(env, &Ctx::new(), &ty))
            .map_err(|error| CheckError {
                node: None,
                message: format!("环境事实 `{}` 的类型无法检查：{error}", decl.name),
            })?;
        if declared_sort != Expr::Sort(0) {
            continue;
        }
        let proposition = normalize(env, &Ctx::new(), &decl.ty).map_err(|error| CheckError {
            node: None,
            message: format!("环境事实 `{}` 无法规范化，无法比较：{error}", decl.name),
        })?;
        facts.push(EnvironmentFact {
            name: decl.name.to_string(),
            key: expression_key(&proposition),
            proposition,
            // `DeclKind::Fact` carries the kernel's identity; the certificate
            // uses its own wire type. The comparison converts the certificate
            // side, so the stored value stays the ledger's own.
            identity: *identity,
            occurred_at: decl.occurred_at.clone(),
            occurred_in: decl.occurred_in.clone(),
            sources: decl.sources.clone(),
        });
    }
    Ok(facts)
}

/// Validate the certificate's per-conclusion witness table.
///
/// Each group names a conclusion and the nodes that independently derive it.
/// A witness node must be a derivation step (`rule_application` or
/// `axiom_instance`), must conclude the group's proposition under kernel
/// conversion, and no two witnesses of one group may be the same argument:
/// identical node ids are rejected, and so are two steps of the same rule (or
/// the same universal fact) with the same binding values. Binding values are
/// compared under kernel conversion by parameter name, independent of the order
/// the JSON lists them in; η-equivalent function values count as the same
/// binding. Group propositions are also de-duplicated and matched against the
/// root under kernel conversion, so an η-variant conclusion cannot slip past
/// the root membership check. A group must list at least one witness; a
/// truncated group must have exactly the per-conclusion bound, and an
/// untruncated group may not exceed it, so the limit cannot be applied silently.
/// The root, when it is a derivation step, must be listed among the witnesses
/// of its own conclusion.
///
/// The table is complete within the certificate: every derivation step
/// (`rule_application` or `axiom_instance`) must appear in the witness group
/// of its own conclusion. A group marked `truncated` is the only allowed
/// omission; an untruncated group that drops a step, or a conclusion with no
/// group at all, is rejected. The check stays inside the certificate: it does
/// not re-search the environment for other witnesses. A listed group is
/// authoritative: a step it names is accepted only under the checks above,
/// and a root whose conclusion has a group must be in it.
fn validate_alternatives(env: &Env, cert: &Certificate) -> Result<(), CheckError> {
    let mut group_props: Vec<(usize, Expr)> = Vec::new();
    for (index, group) in cert.alternatives.iter().enumerate() {
        let fail = |message: String| CheckError {
            node: None,
            message: format!("第 {} 条结论见证：{message}", index + 1),
        };
        let proposition = Expr::from(&group.proposition);
        kernel_check::check(env, &Ctx::new(), &proposition, &Expr::Sort(0))
            .map_err(|error| fail(format!("命题不是命题：{error}")))?;
        for (previous, previous_prop) in &group_props {
            let same = convertible(env, &Ctx::new(), &proposition, previous_prop)
                .map_err(|error| fail(format!("无法判定两个结论见证组的命题是否等价：{error}")))?;
            if same {
                return Err(fail(format!(
                    "同一个结论出现了不止一次（此前是第 {} 条结论见证）",
                    previous + 1
                )));
            }
        }
        group_props.push((index, proposition.clone()));
        if group.witnesses.is_empty() {
            return Err(fail(format!(
                "结论「{}」没有任何见证节点：结论无见证",
                print_expr(&proposition)
            )));
        }
        if group.witnesses.len() > MAX_CERT_WITNESSES_PER_CONCLUSION {
            return Err(fail(format!(
                "见证数量超过每个结论 {MAX_CERT_WITNESSES_PER_CONCLUSION} 条上限：实际 {} 条",
                group.witnesses.len()
            )));
        }
        if group.truncated && group.witnesses.len() != MAX_CERT_WITNESSES_PER_CONCLUSION {
            return Err(fail(format!(
                "标记为已截断，但只记录了 {} 条见证；截断应恰好达到上限 \
                 {MAX_CERT_WITNESSES_PER_CONCLUSION} 条",
                group.witnesses.len()
            )));
        }
        let mut seen_nodes: BTreeSet<NodeId> = BTreeSet::new();
        for witness in &group.witnesses {
            if *witness >= cert.nodes.len() {
                return Err(CheckError::at(
                    *witness,
                    format!(
                        "第 {} 条结论见证引用的节点 {witness} 越界：证书只有 {} 个节点",
                        index + 1,
                        cert.nodes.len()
                    ),
                ));
            }
            if !seen_nodes.insert(*witness) {
                return Err(CheckError::at(
                    *witness,
                    format!(
                        "第 {} 条结论见证把同一个节点 {witness} 列了不止一次：\
                         重复节点不算独立见证",
                        index + 1
                    ),
                ));
            }
        }
        let mut identities: Vec<(NodeId, WitnessIdentity)> = Vec::new();
        for witness in &group.witnesses {
            let node = &cert.nodes[*witness];
            let Some(conclusion) = node_prop(cert, node) else {
                return Err(CheckError::at(
                    *witness,
                    format!(
                        "第 {} 条结论见证引用了不推导任何命题的节点：缺口节点不能是见证",
                        index + 1
                    ),
                ));
            };
            let same = convertible(env, &Ctx::new(), &Expr::from(conclusion), &proposition)
                .map_err(|error| {
                    CheckError::at(
                        *witness,
                        format!(
                            "第 {} 条结论见证无法判定节点结论是否与命题等价：{error}",
                            index + 1
                        ),
                    )
                })?;
            if !same {
                return Err(CheckError::at(
                    *witness,
                    format!(
                        "第 {} 条结论见证：节点 {witness} 证明的是「{}」，不是该结论「{}」",
                        index + 1,
                        print_expr(&Expr::from(conclusion)),
                        print_expr(&proposition)
                    ),
                ));
            }
            let Some(identity) = witness_identity(node) else {
                return Err(CheckError::at(
                    *witness,
                    format!(
                        "第 {} 条结论见证引用的节点不是规则应用或全称公理实例：\
                         假设与解释应用不是推导见证",
                        index + 1
                    ),
                ));
            };
            identities.push((*witness, identity));
        }
        for i in 0..identities.len() {
            for j in (i + 1)..identities.len() {
                let same = same_witness_identity(env, &identities[i].1, &identities[j].1).map_err(
                    |error| {
                        CheckError::at(
                            identities[j].0,
                            format!(
                                "第 {} 条结论见证无法判定两个节点是否同一实例：{error}",
                                index + 1
                            ),
                        )
                    },
                )?;
                if same {
                    return Err(CheckError::at(
                        identities[j].0,
                        format!(
                            "第 {} 条结论见证的节点 {} 与节点 {} 是同一条规则实例\
                             （规则与绑定相同，绑定顺序不影响判定），不算独立见证",
                            index + 1,
                            identities[i].0,
                            identities[j].0
                        ),
                    ));
                }
            }
        }
    }

    // The root's conclusion must be witnessed by the root itself. A group that
    // claims to describe the root while omitting the root node would let a
    // reader believe the shown path is only one alternative when the checked
    // root is another.
    if let Some(root) = cert.root {
        let Some(node) = cert.nodes.get(root) else {
            return Err(CheckError::at(
                root,
                format!(
                    "根节点索引 {root} 越界：证书只有 {} 个节点",
                    cert.nodes.len()
                ),
            ));
        };
        if witness_identity(node).is_some() {
            let root_prop = node_prop(cert, node)
                .ok_or_else(|| CheckError::at(root, "根节点推导不出任何命题".to_owned()))?;
            let root_expr = Expr::from(root_prop);
            for (index, group) in cert.alternatives.iter().enumerate() {
                let same = convertible(
                    env,
                    &Ctx::new(),
                    &root_expr,
                    &Expr::from(&group.proposition),
                )
                .map_err(|message| {
                    CheckError::at(
                        root,
                        format!(
                            "无法判定第 {} 条结论见证的命题与根是否等价：{message}",
                            index + 1
                        ),
                    )
                })?;
                if same && !group.witnesses.contains(&root) {
                    return Err(CheckError::at(
                        root,
                        format!(
                            "根命题「{}」的见证表（第 {} 条）没有列出根节点 {root}：\
                             结论命题与根不一致",
                            print_expr(&root_expr),
                            index + 1
                        ),
                    ));
                }
            }
        }
    }

    // Certificate-internal completeness: every derivation step must appear in
    // the witness group of its own conclusion. A group marked `truncated` is
    // the only allowed omission: it records that more witnesses exist than the
    // bound carries. Clearing the table, dropping a step from its untruncated
    // group, or leaving a group out for a derived conclusion is rejected. This
    // checks only coverage inside the certificate; it does not re-search the
    // environment for other witnesses.
    let mut groups: BTreeMap<String, (bool, &[NodeId])> = BTreeMap::new();
    for group in &cert.alternatives {
        let proposition = Expr::from(&group.proposition);
        let key = key(env, &proposition).map_err(|message| CheckError {
            node: None,
            message,
        })?;
        groups.insert(key, (group.truncated, &group.witnesses));
    }
    for (id, node) in cert.nodes.iter().enumerate() {
        let Some(conclusion) = node_prop(cert, node) else {
            continue;
        };
        if witness_identity(node).is_none() {
            continue;
        }
        let conclusion_expr = Expr::from(conclusion);
        let conclusion_key =
            key(env, &conclusion_expr).map_err(|message| CheckError::at(id, message))?;
        let Some((truncated, witnesses)) = groups.get(&conclusion_key) else {
            return Err(CheckError::at(
                id,
                format!(
                    "推导节点 {id} 证明了「{}」，但见证表中没有该结论对应的见证组：\
                     证书内完备性要求每个推导节点都列入其结论的见证组",
                    print_expr(&conclusion_expr)
                ),
            ));
        };
        if !truncated && !witnesses.contains(&id) {
            return Err(CheckError::at(
                id,
                format!(
                    "推导节点 {id} 证明了「{}」，但未列入其结论的见证组（该组未标记截断）：\
                     删减见证节点不允许",
                    print_expr(&conclusion_expr)
                ),
            ));
        }
    }
    Ok(())
}

/// The identity of a derivation step: kind, rule or axiom name, and the
/// binding values by parameter name. The binding list order is not part of the
/// identity; the checker accepts any order, so the same instance must not
/// become a second witness by reordering its JSON bindings.
struct WitnessIdentity {
    kind: u8,
    name: String,
    bindings: Vec<(String, Expr)>,
    /// The branch/witness structure of the instance. Two rule instances with
    /// the same rule and bindings but different premise choices are different
    /// witnesses, so the choices participate in the identity.
    choice_key: String,
}

/// The identity of a derivation step, if it is one.
///
/// A rule step is identified by its rule name and binding values; a universal
/// instance by its axiom name and binding values. The two kinds never coincide,
/// so a rule and a universal fact named alike remain distinct witnesses.
fn witness_identity(node: &Node) -> Option<WitnessIdentity> {
    let (kind, name, bindings, choices): (
        u8,
        String,
        &Vec<crate::model::Binding>,
        &[PremiseChoice],
    ) = match node {
        Node::RuleApplication {
            rule,
            bindings,
            choices,
            ..
        } => (0u8, rule.clone(), bindings, choices),
        Node::AxiomInstance {
            axiom, bindings, ..
        } => (1u8, axiom.clone(), bindings, &[]),
        Node::Assumption { .. } | Node::InterpretationApplication { .. } | Node::Gap { .. } => {
            return None
        }
    };
    let mut values: Vec<(String, Expr)> = bindings
        .iter()
        .map(|binding| (binding.parameter.clone(), Expr::from(&binding.value)))
        .collect();
    values.sort_by(|left, right| left.0.cmp(&right.0));
    let mut choice_parts: Vec<String> = choices
        .iter()
        .map(|choice| match choice {
            PremiseChoice::Branch { premise, branch } => format!("branch:{premise}:{branch}"),
            PremiseChoice::Witness { premise, witness } => {
                format!("witness:{premise}:{}", expression_key(&Expr::from(witness)))
            }
        })
        .collect();
    choice_parts.sort();
    Some(WitnessIdentity {
        kind,
        name,
        bindings: values,
        choice_key: choice_parts.join(";"),
    })
}

/// Whether two witness identities are the same argument.
///
/// Binding values are compared under kernel conversion (including η), never by
/// their JSON order or printed text.
fn same_witness_identity(
    env: &Env,
    left: &WitnessIdentity,
    right: &WitnessIdentity,
) -> Result<bool, String> {
    if left.kind != right.kind
        || left.name != right.name
        || left.choice_key != right.choice_key
        || left.bindings.len() != right.bindings.len()
    {
        return Ok(false);
    }
    for ((left_name, left_value), (right_name, right_value)) in
        left.bindings.iter().zip(right.bindings.iter())
    {
        if left_name != right_name {
            return Ok(false);
        }
        let same = convertible(env, &Ctx::new(), left_value, right_value)
            .map_err(|error| format!("无法判定两个绑定值是否等价：{error}"))?;
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The identity the certificate's assumption table records for `proposition`.
///
/// [`validate_provenance`] has already established that an assumption side's
/// proposition is listed, so a miss is reported as an error rather than read
/// as an identity-free fact.
fn recorded_identity(
    cert: &Certificate,
    side: Side,
    proposition: &CertExpr,
) -> Result<FactIdentity, String> {
    cert.assumptions
        .iter()
        .find(|entry| &entry.proposition == proposition)
        .map(|entry| entry.identity)
        .ok_or_else(|| {
            format!(
                "{}侧记录为已知事实，但证书的假设表里没有这个命题",
                side_label(side)
            )
        })
}

/// Whether a certificate identity is a strict fact.
///
/// The kernel owns the distinction; the certificate reads it through the
/// conversion instead of restating which identities are strict.
fn is_strict(identity: FactIdentity) -> bool {
    std_deduce_kernel::FactIdentity::from(&identity).is_strict()
}

/// Validate what a conflict's provenance claims, independently of how it was
/// resolved.
///
/// A hand-edited certificate can repeat a rule name on one side, name a rule
/// whose conclusion is a different predicate, or label a side as an assumption
/// that the certificate's assumption table does not list. The reasoner cannot:
/// it builds each side from a `BTreeSet` of real rule instances, records only
/// rules that really concluded the proposition, and lists every assumption it
/// used. This function checks those claims before any resolution is read:
///
/// * every rule witness must name a rule of the environment, and the same side
///   must not name it twice;
/// * the rule's conclusion head must agree with the conflict proposition on
///   that side when both heads are concrete. An opaque head (a parameter or a
///   quantified formula) is not judged, which keeps the check conservative;
/// * a rule side's proposition must not also occur in the certificate's
///   assumption table or be registered as a non-disputed fact in the
///   environment: a proposition is one thing, and a fact cannot be relabelled
///   as a rule derivation to hide the evidence;
/// * an assumption side's proposition must occur in the certificate's
///   assumption table, compared as a `CertExpr` and independent of order.
///
/// When the certificate records a derivation step for the side's proposition,
/// each listed rule must be one of those steps: the rule name and the step's
/// recorded conclusion must agree, so a rule that was never the instance on
/// this side is rejected. A conflict recorded without its proof steps has no
/// node to re-derive from, so the environment head check above is the
/// available judgement.
fn validate_provenance(
    env: &Env,
    cert: &Certificate,
    facts: &[EnvironmentFact],
    index: usize,
    conflict: &Conflict,
) -> Result<(), CheckError> {
    let fail = |message: String| CheckError {
        node: None,
        message: format!("第 {} 个冲突：{message}", index + 1),
    };
    for (label, proposition, provenance) in [
        ("左", &conflict.left, &conflict.left_by),
        ("右", &conflict.right, &conflict.right_by),
    ] {
        match provenance {
            Provenance::Rules { rules } => {
                // A proposition is one thing: a side the certificate lists as
                // an assumed fact (or the environment registers as one)
                // cannot also be recorded as a rule derivation. The reasoner
                // never produces this combination — a fact side is supported by
                // the fact, not by rules — so it is a hand-edited record trying
                // to hide the fact that the side is an assumption.
                let proposition_expr = Expr::from(proposition);
                for entry in &cert.assumptions {
                    let same = entry.proposition == *proposition
                        || convertible(
                            env,
                            &Ctx::new(),
                            &Expr::from(&entry.proposition),
                            &proposition_expr,
                        )
                        .map_err(|error| {
                            fail(format!(
                                "无法判定{label}侧命题是否与证书假设表等价：{error}"
                            ))
                        })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已作为事实列在假设表里，不能同时记为规则推导",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
                let proposition_key = key(env, &proposition_expr).map_err(fail)?;
                for fact in facts {
                    if !fact.identity.seeds_derivation() {
                        continue;
                    }
                    let same = fact.key == proposition_key
                        || convertible(env, &Ctx::new(), &fact.proposition, &proposition_expr)
                            .map_err(|error| {
                                fail(format!(
                                    "无法判定{label}侧命题是否与环境中事实 `{}` 等价：{error}",
                                    fact.name
                                ))
                            })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已在环境中登记为事实，不能同时记为规则推导",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
                let mut seen: BTreeSet<&str> = BTreeSet::new();
                for rule in rules {
                    if !seen.insert(rule.as_str()) {
                        return Err(fail(format!(
                            "同一侧的规则见证重复：`{rule}` 在{label}侧出现了不止一次"
                        )));
                    }
                    let Some(declaration) = env.get(rule) else {
                        return Err(fail(format!("{label}侧引用的规则 `{rule}` 不在环境中")));
                    };
                    let DeclKind::Rule(declared) = &declaration.kind else {
                        return Err(fail(format!("{label}侧引用的 `{rule}` 不是规则")));
                    };
                    let Some(rule_head) =
                        closure::concrete_head(env, &declared.open_conclusion()).map_err(fail)?
                    else {
                        // The rule's conclusion head is not concrete (it is a
                        // parameter or a quantified form), so head agreement
                        // cannot be judged. Stay conservative.
                        continue;
                    };
                    let Some(proposition_head) =
                        closure::concrete_head(env, &Expr::from(proposition)).map_err(fail)?
                    else {
                        continue;
                    };
                    if rule_head != proposition_head {
                        return Err(fail(format!(
                            "规则 `{rule}` 的结论头与冲突命题不符：规则结论是 `{rule_head}`，\
                             冲突命题的头是 `{proposition_head}`"
                        )));
                    }
                }
                // Re-derive the instance inside the certificate: when the
                // certificate records a derivation step for this proposition,
                // each listed rule must be one of those steps, so matching only
                // the environment rule's conclusion head cannot accept a rule
                // that was never the instance on this side. A conflict recorded
                // without its proof steps has no node to re-derive from, so the
                // environment head check above is the available judgement. An
                // empty list records that the witnesses could not be rebuilt.
                let mut instance_rules: BTreeSet<&str> = BTreeSet::new();
                let mut any_step_for_proposition = false;
                for node in &cert.nodes {
                    let Some(conclusion) = node_prop(cert, node) else {
                        continue;
                    };
                    let same =
                        convertible(env, &Ctx::new(), &Expr::from(conclusion), &proposition_expr)
                            .map_err(|error| {
                            fail(format!("无法判定{label}侧规则节点结论是否等价：{error}"))
                        })?;
                    if !same {
                        continue;
                    }
                    any_step_for_proposition = true;
                    if let Node::RuleApplication {
                        rule: node_rule, ..
                    } = node
                    {
                        instance_rules.insert(node_rule.as_str());
                    }
                }
                if any_step_for_proposition {
                    for rule in rules {
                        if !instance_rules.contains(rule.as_str()) {
                            return Err(fail(format!(
                                "{label}侧规则见证 `{rule}` 在证书中没有对应的规则实例节点推出「{}」：\
                                 规则实例必须能从证书节点重导（规则名、绑定与结论一致）",
                                print_expr(&proposition_expr)
                            )));
                        }
                    }
                }
            }
            Provenance::Axiom { axiom } => {
                // A universal elimination is a derivation, so it cannot also be
                // an assumed fact or an environment fact: the reasoner records
                // a fact side as `assumption`, and a hand-edited record must
                // not relabel evidence as a derivation.
                let proposition_expr = Expr::from(proposition);
                for entry in &cert.assumptions {
                    let same = entry.proposition == *proposition
                        || convertible(
                            env,
                            &Ctx::new(),
                            &Expr::from(&entry.proposition),
                            &proposition_expr,
                        )
                        .map_err(|error| {
                            fail(format!(
                                "无法判定{label}侧命题是否与证书假设表等价：{error}"
                            ))
                        })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已作为事实列在假设表里，不能同时记为公理实例",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
                let proposition_key = key(env, &proposition_expr).map_err(fail)?;
                for fact in facts {
                    if !fact.identity.seeds_derivation() {
                        continue;
                    }
                    let same = fact.key == proposition_key
                        || convertible(env, &Ctx::new(), &fact.proposition, &proposition_expr)
                            .map_err(|error| {
                                fail(format!(
                                    "无法判定{label}侧命题是否与环境中事实 `{}` 等价：{error}",
                                    fact.name
                                ))
                            })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已在环境中登记为事实，不能同时记为公理实例",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
                let Some(declaration) = env.get(axiom) else {
                    return Err(fail(format!(
                        "{label}侧引用的全称公理 `{axiom}` 不在环境中"
                    )));
                };
                let DeclKind::Fact { identity } = &declaration.kind else {
                    return Err(fail(format!(
                        "{label}侧引用的 `{axiom}` 不是断言命题的事实声明，不能是公理实例的来源"
                    )));
                };
                if !identity.seeds_derivation() {
                    return Err(fail(format!(
                        "{label}侧引用的 `{axiom}` 登记为「{}」，不能作为公理实例化的依据",
                        identity.label_zh()
                    )));
                }
                let Some((_, body)) = named_binders(env, &declaration.ty)
                    .map_err(|error| fail(format!("无法解析全称公理 `{axiom}` 的类型：{error}")))?
                else {
                    return Err(fail(format!(
                        "{label}侧引用的 `{axiom}` 的类型不是带命名绑定变量的全称命题"
                    )));
                };
                let Some(axiom_head) = closure::concrete_head(env, &body).map_err(fail)? else {
                    // The body's head is not concrete (for example a
                    // proposition-valued variable), so head agreement cannot
                    // be judged. Stay conservative.
                    continue;
                };
                let Some(proposition_head) =
                    closure::concrete_head(env, &Expr::from(proposition)).map_err(fail)?
                else {
                    continue;
                };
                if axiom_head != proposition_head {
                    return Err(fail(format!(
                        "全称公理 `{axiom}` 的命题体头是 `{axiom_head}`，\
                         而{label}侧冲突命题的头是 `{proposition_head}`"
                    )));
                }
                // When the certificate records a derivation step for this
                // proposition, the named universal instance must appear as an
                // `axiom_instance` node concluding it, so a forged axiom name
                // cannot stand on the head match alone. A conflict recorded
                // without its proof steps is judged at the environment level.
                let mut instance_found = false;
                let mut any_step_for_proposition = false;
                for node in &cert.nodes {
                    let Some(conclusion) = node_prop(cert, node) else {
                        continue;
                    };
                    let same =
                        convertible(env, &Ctx::new(), &Expr::from(conclusion), &proposition_expr)
                            .map_err(|error| {
                            fail(format!(
                                "无法判定{label}侧公理实例节点结论是否等价：{error}"
                            ))
                        })?;
                    if !same {
                        continue;
                    }
                    any_step_for_proposition = true;
                    if let Node::AxiomInstance {
                        axiom: node_axiom, ..
                    } = node
                    {
                        if node_axiom == axiom {
                            instance_found = true;
                        }
                    }
                }
                if any_step_for_proposition && !instance_found {
                    return Err(fail(format!(
                        "{label}侧公理见证 `{axiom}` 在证书中没有对应的公理实例节点推出「{}」：\
                         公理实例必须能从证书节点重导",
                        print_expr(&proposition_expr)
                    )));
                }
            }
            Provenance::Interpretation { interpretation } => {
                let Some(entry) = cert.interpretations.get(*interpretation) else {
                    return Err(fail(format!(
                        "{label}侧记录为解释推出，但证书只有 {} 条解释，没有第 {interpretation} 条",
                        cert.interpretations.len()
                    )));
                };
                let proposition_expr = Expr::from(proposition);
                let to = Expr::from(&entry.to);
                let same =
                    convertible(env, &Ctx::new(), &to, &proposition_expr).map_err(|error| {
                        fail(format!("无法判定{label}侧命题是否等于解释的 to：{error}"))
                    })?;
                if !same {
                    return Err(fail(format!(
                        "{label}侧命题「{}」与解释 `{}` 的 to「{}」在内核下不等价",
                        print_expr(&proposition_expr),
                        entry.id,
                        print_expr(&to)
                    )));
                }
                // A proposition is one thing: a side recorded as licensed by
                // an interpretation cannot also be an assumed fact or an
                // environment fact. The reasoner never produces that
                // combination, so it is a hand-edited record.
                for assumption in &cert.assumptions {
                    let same = assumption.proposition == *proposition
                        || convertible(
                            env,
                            &Ctx::new(),
                            &Expr::from(&assumption.proposition),
                            &proposition_expr,
                        )
                        .map_err(|error| {
                            fail(format!(
                                "无法判定{label}侧命题是否与证书假设表等价：{error}"
                            ))
                        })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已作为事实列在假设表里，不能同时记为解释推出",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
                let proposition_key = key(env, &proposition_expr).map_err(fail)?;
                for fact in facts {
                    if !fact.identity.seeds_derivation() {
                        continue;
                    }
                    let same = fact.key == proposition_key
                        || convertible(env, &Ctx::new(), &fact.proposition, &proposition_expr)
                            .map_err(|error| {
                                fail(format!(
                                    "无法判定{label}侧命题是否与环境中事实 `{}` 等价：{error}",
                                    fact.name
                                ))
                            })?;
                    if same {
                        return Err(fail(format!(
                            "{label}侧命题「{}」已在环境中登记为事实，不能同时记为解释推出",
                            print_expr(&proposition_expr)
                        )));
                    }
                }
            }
            Provenance::Assumption => {
                if !cert
                    .assumptions
                    .iter()
                    .any(|entry| &entry.proposition == proposition)
                {
                    return Err(fail(format!(
                        "{label}侧记录为已知事实，但证书的假设表里没有这个命题"
                    )));
                }
            }
        }
    }
    Ok(())
}

/// Validate one recorded conflict resolution against the environment and the
/// assumptions' identities, and return how many priority edges it compared.
///
/// A fact identity decides whether a fact can win: only a strict fact
/// (`verified` or `stipulated`) defeats a rule conclusion or a claim, while a
/// claim (`user_asserted` or `assumed`) never does. The records the reasoner
/// writes follow that matrix; a hand-edited certificate that claims otherwise
/// is rejected here rather than read as a legal adjudication.
fn validate_resolution(
    env: &Env,
    priority: &PriorityGraph,
    cert: &Certificate,
    index: usize,
    conflict: &Conflict,
) -> Result<usize, CheckError> {
    let fail = |message: String| CheckError {
        node: None,
        message: format!("第 {} 个冲突：{message}", index + 1),
    };
    match &conflict.resolution {
        Resolution::Defeated { winner, basis } => match basis {
            ResolutionBasis::Assumption => {
                let (winner_by, loser_by) = provenance_by_side(conflict, *winner);
                if !matches!(winner_by, Provenance::Assumption) {
                    return Err(fail(format!(
                        "以严格事实为裁决依据，但胜方（{}）不是假设",
                        side_label(*winner)
                    )));
                }
                let (winner_prop, loser_prop) = proposition_by_side(conflict, *winner);
                let winner_identity =
                    recorded_identity(cert, *winner, winner_prop).map_err(fail)?;
                if !is_strict(winner_identity) {
                    return Err(fail(format!(
                        "以严格事实为裁决依据，但胜方（{}）登记为{}，不是严格事实",
                        side_label(*winner),
                        winner_identity.label_zh()
                    )));
                }
                // A fact loser must be a claim: two strict facts have no order
                // between them, so that conflict stays unresolved. A rule
                // loser is the ordinary strict-fact-beats-defeasible case.
                if matches!(loser_by, Provenance::Assumption) {
                    let loser_side = match winner {
                        Side::Left => Side::Right,
                        Side::Right => Side::Left,
                    };
                    let loser_identity =
                        recorded_identity(cert, loser_side, loser_prop).map_err(fail)?;
                    if is_strict(loser_identity) {
                        return Err(fail(
                            "两侧都是严格事实：严格事实之间没有先后，不能判出一方胜出".to_owned(),
                        ));
                    }
                }
                Ok(0)
            }
            ResolutionBasis::Priority { edges } => {
                let left = rule_side(priority, conflict, Side::Left).map_err(fail)?;
                let right = rule_side(priority, conflict, Side::Right).map_err(fail)?;
                let (winners, losers) = match winner {
                    Side::Left => (&left, &right),
                    Side::Right => (&right, &left),
                };
                if edges.is_empty() {
                    return Err(fail("以优先关系裁决，但没有记录任何优先边".to_owned()));
                }
                for edge in edges {
                    if !winners.iter().any(|rule| rule == &edge.winner)
                        || !losers.iter().any(|rule| rule == &edge.loser)
                    {
                        return Err(fail(format!(
                            "优先边「{} over {}」的方向与裁决不符：胜方必须指向败方",
                            edge.winner, edge.loser
                        )));
                    }
                    let declared = priority.declaration_matches(edge);
                    if !declared {
                        return Err(fail(format!(
                            "环境中没有与记录完全相同的优先声明「{} over {}」：\
                             方向、声明者、子句和出处必须逐项一致",
                            edge.winner, edge.loser
                        )));
                    }
                    if !priority.is_effective(&edge.winner, &edge.loser) {
                        return Err(fail(format!(
                            "优先边「{} over {}」落在优先级环内，不能用于裁决",
                            edge.winner, edge.loser
                        )));
                    }
                    let templates = priority.templates_for(edge).ok_or_else(|| {
                        fail(format!(
                            "优先边「{} over {}」在环境中找不到对应的声明条件模板",
                            edge.winner, edge.loser
                        ))
                    })?;
                    validate_edge_conditions(env, cert, conflict, *winner, edge, templates)?;
                }
                for winner_rule in winners {
                    for loser_rule in losers {
                        if !edges
                            .iter()
                            .any(|edge| &edge.winner == winner_rule && &edge.loser == loser_rule)
                        {
                            return Err(fail(format!(
                                "胜方规则 `{winner_rule}` 与败方规则 `{loser_rule}` 之间没有记录优先边"
                            )));
                        }
                    }
                }
                let loser_side = match winner {
                    Side::Left => Side::Right,
                    Side::Right => Side::Left,
                };
                // Coverage is recomputed per winner-witness × loser-witness
                // pair: a conditional edge covers a pair only when every clause
                // evaluates to true on that pair. The cycle filter and
                // reachability still run on the name-level graph; only the
                // "does this edge cover this pair" judgement is conditional.
                if !side_covered(env, cert, conflict, *winner, winners, losers, priority)
                    .map_err(fail)?
                {
                    return Err(fail(
                        "按环境重算，胜方没有逐见证对完整覆盖败方：不能判为已裁决".to_owned(),
                    ));
                }
                if side_covered(env, cert, conflict, loser_side, losers, winners, priority)
                    .map_err(fail)?
                {
                    return Err(fail(
                        "按环境重算，败方也逐见证对覆盖了胜方：双方互斥，不能判出一方胜出"
                            .to_owned(),
                    ));
                }
                Ok(edges.len())
            }
        },
        Resolution::Unresolved { reason } => match reason {
            UnresolvedReason::ConflictingAssumptions => {
                if !matches!(conflict.left_by, Provenance::Assumption)
                    || !matches!(conflict.right_by, Provenance::Assumption)
                {
                    return Err(fail(
                        "记录为事实之间的未决冲突，但至少一侧不是假设".to_owned(),
                    ));
                }
                let left = recorded_identity(cert, Side::Left, &conflict.left).map_err(fail)?;
                let right = recorded_identity(cert, Side::Right, &conflict.right).map_err(fail)?;
                // Two strict facts have no order between them, and two claims
                // are both unproved. A strict fact against a claim is decided
                // by the strict fact and must be recorded as a defeat.
                if is_strict(left) != is_strict(right) {
                    return Err(fail(format!(
                        "记录为事实之间的未决冲突，但左侧登记为{}、右侧登记为{}：\
                         严格事实应当胜出",
                        left.label_zh(),
                        right.label_zh()
                    )));
                }
                Ok(0)
            }
            UnresolvedReason::NonStrictFact { identity } => {
                // The reason is about one claim facing one conclusion: a rule
                // application or an interpretation application.
                let (fact_side, fact_prop) = match (&conflict.left_by, &conflict.right_by) {
                    (
                        Provenance::Assumption,
                        Provenance::Rules { .. }
                        | Provenance::Axiom { .. }
                        | Provenance::Interpretation { .. },
                    ) => (Side::Left, &conflict.left),
                    (
                        Provenance::Rules { .. }
                        | Provenance::Axiom { .. }
                        | Provenance::Interpretation { .. },
                        Provenance::Assumption,
                    ) => (Side::Right, &conflict.right),
                    _ => {
                        return Err(fail(
                            "记录为未经证明的主张与规则、公理或解释结论之间的未决冲突，\
                             但两侧必须一侧是事实、另一侧是规则、公理或解释"
                                .to_owned(),
                        ));
                    }
                };
                // A claim never defeats a rule conclusion, and a rule
                // conclusion never proves a claim false. Only a claim may be
                // recorded under this reason; the identity the reason names
                // must be the one the assumption table records, so the
                // certificate cannot label a strict fact as merely asserted.
                if !matches!(
                    *identity,
                    FactIdentity::UserAsserted | FactIdentity::Assumed
                ) {
                    return Err(fail(format!(
                        "记录为未经证明的主张，但记录的身份是{}：\
                         该原因只记录 user_asserted 或 assumed",
                        identity.label_zh()
                    )));
                }
                let recorded = recorded_identity(cert, fact_side, fact_prop).map_err(fail)?;
                if recorded != *identity {
                    return Err(fail(format!(
                        "记录的身份是{}，而假设表把该命题登记为{}",
                        identity.label_zh(),
                        recorded.label_zh()
                    )));
                }
                Ok(0)
            }
            UnresolvedReason::UnknownWitnesses => {
                // A fact can never leave a conflict unresolved for want of
                // rule witnesses: a strict fact wins, and a claim facing a
                // rule conclusion is recorded as `non_strict_fact`. The same
                // holds for an interpretation witness, which is never a lost
                // rule list.
                if matches!(conflict.left_by, Provenance::Assumption)
                    || matches!(conflict.right_by, Provenance::Assumption)
                {
                    return Err(fail(
                        "一侧是事实时，只能是事实胜出或主张未决，不能记录为见证无法重建".to_owned(),
                    ));
                }
                if matches!(conflict.left_by, Provenance::Interpretation { .. })
                    || matches!(conflict.right_by, Provenance::Interpretation { .. })
                {
                    return Err(fail(
                        "一侧是解释推出的结论时，解释见证就是解释声明，不能记录为见证无法重建"
                            .to_owned(),
                    ));
                }
                if matches!(conflict.left_by, Provenance::Axiom { .. })
                    || matches!(conflict.right_by, Provenance::Axiom { .. })
                {
                    return Err(fail(
                        "一侧是公理实例时，见证就是那条全称公理，不能记录为见证无法重建".to_owned(),
                    ));
                }
                let lost = matches!(&conflict.left_by, Provenance::Rules { rules } if rules.is_empty())
                    || matches!(&conflict.right_by, Provenance::Rules { rules } if rules.is_empty());
                if !lost {
                    return Err(fail("记录为见证无法重建，但两侧都有规则见证".to_owned()));
                }
                Ok(0)
            }
            UnresolvedReason::NoPriority => {
                let no_declared_order =
                    matches!(conflict.left_by, Provenance::Interpretation { .. })
                        || matches!(conflict.right_by, Provenance::Interpretation { .. })
                        || matches!(conflict.left_by, Provenance::Axiom { .. })
                        || matches!(conflict.right_by, Provenance::Axiom { .. });
                if no_declared_order {
                    // A priority orders rules only, so no declared edge can
                    // involve an interpretation or a universal instance. A
                    // fact side, however, must be recorded as a defeat or as
                    // `non_strict_fact`.
                    if matches!(conflict.left_by, Provenance::Assumption)
                        || matches!(conflict.right_by, Provenance::Assumption)
                    {
                        return Err(fail(
                            "一侧是事实、另一侧是解释或公理实例时，应记录事实胜出或主张未决，\
                             不能记录为没有优先关系"
                                .to_owned(),
                        ));
                    }
                    return Ok(0);
                }
                let left = rule_side(priority, conflict, Side::Left).map_err(fail)?;
                let right = rule_side(priority, conflict, Side::Right).map_err(fail)?;
                let declared = priority.declared_between(&left, &right);
                if !declared.is_empty() {
                    return Err(fail(format!(
                        "环境在两侧规则之间声明了 {} 条优先边，不能记录为没有优先关系",
                        declared.len()
                    )));
                }
                Ok(0)
            }
            UnresolvedReason::PriorityUnusable { declared } => {
                // An empty list is not "declared but unusable": the reasoner
                // only records this reason when at least one priority is
                // declared between the sides. With no edge at all, the honest
                // record is `NoPriority`.
                if declared.is_empty() {
                    return Err(fail(
                        "记录为已有优先声明但不足以裁决，却没有任何已声明边；\
                         这种情况应记录为没有优先关系（no_priority）"
                            .to_owned(),
                    ));
                }
                let left = rule_side(priority, conflict, Side::Left).map_err(fail)?;
                let right = rule_side(priority, conflict, Side::Right).map_err(fail)?;
                let expected = priority.declared_between(&left, &right);
                if !same_edge_multiset(priority, &expected, declared).map_err(fail)? {
                    return Err(fail(
                        "记录的优先边与环境中两侧之间的全部声明不一致：漏列、多列、出处或条件模板不符"
                            .to_owned(),
                    ));
                }
                if priority.beats(&left, &right) || priority.beats(&right, &left) {
                    return Err(fail(
                        "按环境重算，一侧已能完整覆盖另一侧，应判为已裁决".to_owned(),
                    ));
                }
                Ok(declared.len())
            }
            UnresolvedReason::ConditionFailed { declared }
            | UnresolvedReason::ConditionUndecided { declared } => {
                if declared.is_empty() {
                    return Err(fail("记录为条件未决却没有任何相关优先边".to_owned()));
                }
                let recorded_failed = matches!(reason, UnresolvedReason::ConditionFailed { .. });
                let left = rule_side(priority, conflict, Side::Left).map_err(fail)?;
                let right = rule_side(priority, conflict, Side::Right).map_err(fail)?;
                let expected = priority.declared_between(&left, &right);
                if !same_edge_multiset(priority, &expected, declared).map_err(fail)? {
                    return Err(fail(
                        "记录的优先边与环境中两侧之间的全部声明不一致：漏列、多列、出处或条件模板不符"
                            .to_owned(),
                    ));
                }
                // Recompute each edge's condition class over every witness
                // pair, then aggregate at conflict level. The reasoner classifies
                // undecided before failed: an edge with an undecided clause on
                // any pair is undecided unless some other pair fails; at
                // conflict level an undecided edge outranks a failed one.
                let mut edge_classes: Vec<ConditionClass> = Vec::new();
                for edge in declared {
                    let winner_side = if left.iter().any(|rule| rule == &edge.winner) {
                        Side::Left
                    } else {
                        Side::Right
                    };
                    let templates = priority.templates_for(edge).ok_or_else(|| {
                        fail(format!(
                            "优先边「{} over {}」在环境中找不到对应的声明条件模板",
                            edge.winner, edge.loser
                        ))
                    })?;
                    let class = validate_edge_conditions(
                        env,
                        cert,
                        conflict,
                        winner_side,
                        edge,
                        templates,
                    )?;
                    edge_classes.push(class);
                }
                let recomputed = aggregate_condition_classes(&edge_classes);
                match (recorded_failed, recomputed) {
                    (false, ConditionClass::Failed) => {
                        return Err(fail(
                            "条件重算为不成立（condition_failed），证书却记为无法判定（condition_undecided）"
                                .to_owned(),
                        ));
                    }
                    (true, ConditionClass::Undecided) => {
                        return Err(fail(
                            "条件重算为无法判定（condition_undecided），证书却记为不成立（condition_failed）"
                                .to_owned(),
                        ));
                    }
                    _ => {}
                }
                let left_covers =
                    side_covered(env, cert, conflict, Side::Left, &left, &right, priority)
                        .map_err(fail)?;
                let right_covers =
                    side_covered(env, cert, conflict, Side::Right, &right, &left, priority)
                        .map_err(fail)?;
                if left_covers || right_covers {
                    return Err(fail(
                        "按环境重算，一侧已能完整覆盖另一侧，应判为已裁决".to_owned(),
                    ));
                }
                Ok(declared.len())
            }
        },
    }
}

/// The two sides' provenances, winner first.
fn provenance_by_side(conflict: &Conflict, winner: Side) -> (&Provenance, &Provenance) {
    match winner {
        Side::Left => (&conflict.left_by, &conflict.right_by),
        Side::Right => (&conflict.right_by, &conflict.left_by),
    }
}

/// The two sides' propositions, winner first.
fn proposition_by_side(conflict: &Conflict, winner: Side) -> (&CertExpr, &CertExpr) {
    match winner {
        Side::Left => (&conflict.left, &conflict.right),
        Side::Right => (&conflict.right, &conflict.left),
    }
}

fn side_label(side: Side) -> &'static str {
    match side {
        Side::Left => "左",
        Side::Right => "右",
    }
}

/// The rules of one side of a conflict, checked to be a non-empty list of
/// rules that exist in the environment.
///
/// The checker does not re-derive the instances (the certificate's node graph
/// is checked separately and the provenance lists no bindings), but a rule
/// that is not in the environment cannot carry a priority either.
fn rule_side(
    priority: &PriorityGraph,
    conflict: &Conflict,
    side: Side,
) -> Result<Vec<String>, String> {
    let (label, provenance) = match side {
        Side::Left => ("左", &conflict.left_by),
        Side::Right => ("右", &conflict.right_by),
    };
    let Provenance::Rules { rules } = provenance else {
        return Err(format!("{label}侧不是规则推出的结论，不能按优先关系判断"));
    };
    if rules.is_empty() {
        return Err(format!(
            "{label}侧的规则见证为空：无法核对优先关系，这种情况应记录为见证无法重建"
        ));
    }
    for rule in rules {
        if !priority.rules.contains(rule) {
            return Err(format!("{label}侧引用的规则 `{rule}` 不在环境中"));
        }
    }
    Ok(rules.clone())
}

/// Locate the recorded rule-application witness that derives `proposition`
/// with `rule`, and return its parameter bindings. The checker only reads
/// nodes the certificate already records; it does not re-run the reasoner or
/// fall back to a main witness.
/// One recorded rule-application witness: its certificate node id (so an error
/// can name the offending node) and its parameter bindings.
struct Witness {
    node: NodeId,
    bindings: Vec<(String, Expr)>,
}

/// All recorded rule-application witnesses that derive `proposition` with
/// `rule`, each with its parameter bindings. A witness is identified by the
/// triple proposition + rule name + binding structure; when the same rule
/// fires under several bindings, every distinct binding set is returned so
/// the caller can lock onto the one its recorded instance closes to, instead
/// of guessing the first or last match. Sets with an identical binding
/// structure are deduplicated; the retained node id is the first occurrence.
fn side_witness_sets(
    env: &Env,
    cert: &Certificate,
    proposition: &CertExpr,
    rule: &str,
) -> Result<Vec<Witness>, String> {
    let prop = Expr::from(proposition);
    let mut witnesses: Vec<Witness> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for (node_id, node) in cert.nodes.iter().enumerate() {
        let Node::RuleApplication {
            rule: node_rule,
            bindings,
            ..
        } = node
        else {
            continue;
        };
        if node_rule != rule {
            continue;
        }
        let Some(conclusion) = node_prop(cert, node) else {
            continue;
        };
        let same = convertible(env, &Ctx::new(), &prop, &Expr::from(conclusion))
            .map_err(|error| format!("无法判定两侧结论是否等价：{error}"))?;
        if !same {
            continue;
        }
        let values: Vec<(String, Expr)> = bindings
            .iter()
            .map(|binding| (binding.parameter.clone(), Expr::from(&binding.value)))
            .collect();
        let key = binding_set_key(&values);
        if seen.insert(key) {
            witnesses.push(Witness {
                node: node_id,
                bindings: values,
            });
        }
    }
    Ok(witnesses)
}

/// Structural dedup key for a binding list: parameter names sorted, each
/// value compared by its expression key. Reordering bindings does not create
/// a second witness.
fn binding_set_key(bindings: &[(String, Expr)]) -> String {
    let mut pairs: Vec<(&String, &Expr)> =
        bindings.iter().map(|(name, value)| (name, value)).collect();
    pairs.sort_by_key(|(name, _)| *name);
    pairs
        .iter()
        .map(|(name, value)| format!("{name}={}", expression_key(value)))
        .collect::<Vec<_>>()
        .join(";")
}

/// Substitute the closed bindings of the two witnesses into an edge condition
/// template, mirroring the reasoner's closure: `w.<p>` takes the winner
/// bindings, `l.<q>` the loser bindings. A placeholder whose parameter is
/// absent from the side's binding table is an explicit certificate mismatch:
/// the checker never leaves a `w.`/`l.` placeholder open to be evaluated.
fn close_condition(
    pattern: &Expr,
    winner: &[(String, Expr)],
    loser: &[(String, Expr)],
) -> Result<Expr, String> {
    match pattern {
        Expr::Const(name) => {
            if let Some(rest) = name.strip_prefix("w.") {
                winner
                    .iter()
                    .rev()
                    .find(|(key, _)| key == rest)
                    .map(|(_, value)| value.clone())
                    .ok_or_else(|| {
                        format!(
                            "条件占位 `w.{rest}` 在胜方见证的绑定表中缺失：证书绑定与规则实例不符"
                        )
                    })
            } else if let Some(rest) = name.strip_prefix("l.") {
                loser
                    .iter()
                    .rev()
                    .find(|(key, _)| key == rest)
                    .map(|(_, value)| value.clone())
                    .ok_or_else(|| {
                        format!(
                            "条件占位 `l.{rest}` 在败方见证的绑定表中缺失：证书绑定与规则实例不符"
                        )
                    })
            } else {
                Ok(pattern.clone())
            }
        }
        Expr::App { func, arg } => Ok(Expr::App {
            func: Box::new(close_condition(func, winner, loser)?),
            arg: Box::new(close_condition(arg, winner, loser)?),
        }),
        other => Ok(other.clone()),
    }
}

/// Recomputed status of one condition clause over a witness pair.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConditionClass {
    /// Every clause evaluated to true for this pair.
    Holds,
    /// At least one clause evaluated to false: the edge is unavailable.
    Failed,
    /// No clause failed, but at least one could not be decided: the edge is
    /// unavailable and the conflict stays open.
    Undecided,
}

/// Evaluate one closed clause and classify it. A kernel evaluation error
/// (overflow, arity or sort mismatch) propagates as an explicit failure; it
/// is never collapsed into an undecided condition.
fn classify_clause(env: &Env, instance: &Expr) -> Result<ConditionClass, String> {
    let evaluated =
        evaluate_arithmetic(env, instance).map_err(|error| format!("条件实例无法求值：{error}"))?;
    Ok(match std_deduce_kernel::builtin::truth_value(&evaluated) {
        Some(true) => ConditionClass::Holds,
        Some(false) => ConditionClass::Failed,
        None => ConditionClass::Undecided,
    })
}

/// Combine clause statuses the way the reasoner classifies an edge: one
/// false clause makes the edge failed; otherwise an undecided clause makes it
/// undecided; only all true clauses hold.
fn combine_clause_classes(classes: &[ConditionClass]) -> ConditionClass {
    if classes.contains(&ConditionClass::Failed) {
        ConditionClass::Failed
    } else if classes.contains(&ConditionClass::Undecided) {
        ConditionClass::Undecided
    } else {
        ConditionClass::Holds
    }
}

/// Combine edge statuses at conflict level: an undecided edge outranks a
/// failed one, mirroring the reasoner's unresolved-reason ordering.
fn aggregate_condition_classes(classes: &[ConditionClass]) -> ConditionClass {
    if classes.contains(&ConditionClass::Undecided) {
        ConditionClass::Undecided
    } else if classes.contains(&ConditionClass::Failed) {
        ConditionClass::Failed
    } else {
        ConditionClass::Holds
    }
}

/// Recheck one recorded priority edge's condition records against the
/// environment declaration and the cited witness bindings. The recorded
/// boolean is never trusted: the checker closes the template with the two
/// sides' bindings and evaluates the comparison itself.
fn validate_edge_conditions(
    env: &Env,
    cert: &Certificate,
    conflict: &Conflict,
    winner_side: Side,
    edge: &PriorityEdge,
    templates: &[Expr],
) -> Result<ConditionClass, CheckError> {
    let fail = |node: Option<NodeId>, message: String| CheckError { node, message };
    if templates.is_empty() && !edge.conditions.is_empty() {
        return Err(fail(
            None,
            format!(
                "环境中「{} over {}」是无条件边，证书却记录了条件记录",
                edge.winner, edge.loser
            ),
        ));
    }
    if !templates.is_empty() && edge.conditions.is_empty() {
        return Err(fail(
            None,
            format!(
                "环境中「{} over {}」声明了实例条件，证书漏记条件记录",
                edge.winner, edge.loser
            ),
        ));
    }
    if templates.len() != edge.conditions.len() {
        return Err(fail(
            None,
            format!(
                "条件条数不符：环境声明 {} 条，证书记录 {} 条",
                templates.len(),
                edge.conditions.len()
            ),
        ));
    }
    if templates.is_empty() && edge.conditions.is_empty() {
        return Ok(ConditionClass::Holds);
    }
    let (winner_prop, loser_prop) = match winner_side {
        Side::Left => (&conflict.left, &conflict.right),
        Side::Right => (&conflict.right, &conflict.left),
    };
    let winner_witnesses = side_witness_sets(env, cert, winner_prop, &edge.winner)
        .map_err(|error| fail(None, error))?;
    let loser_witnesses =
        side_witness_sets(env, cert, loser_prop, &edge.loser).map_err(|error| fail(None, error))?;
    if winner_witnesses.is_empty() {
        return Err(fail(
            None,
            format!(
                "定位不到规则 `{}` 在胜方结论「{}」下的见证节点：无法复核实例条件绑定",
                edge.winner,
                print_expr(&Expr::from(winner_prop))
            ),
        ));
    }
    if loser_witnesses.is_empty() {
        return Err(fail(
            None,
            format!(
                "定位不到规则 `{}` 在败方结论「{}」下的见证节点：无法复核实例条件绑定",
                edge.loser,
                print_expr(&Expr::from(loser_prop))
            ),
        ));
    }
    // Lock the specific winner/loser witness pair whose bindings close the
    // first recorded instance. When the same rule fires under several
    // bindings, the structural instance match disambiguates the pair; the
    // checker never guesses the first or last node, and a swapped side binding
    // cannot reproduce the recorded instance. Zero matches means the bindings
    // were crossed or swapped; more than one match means the certificate is
    // ambiguous and must not be resolved by picking one witness.
    let recorded_instance = expression_key(&Expr::from(&edge.conditions[0].instance));
    let first_template = &templates[0];
    let mut matched: Vec<(&Witness, &Witness)> = Vec::new();
    for winner in &winner_witnesses {
        for loser in &loser_witnesses {
            let Ok(closed) = close_condition(first_template, &winner.bindings, &loser.bindings)
            else {
                continue;
            };
            if expression_key(&closed) == recorded_instance {
                matched.push((winner, loser));
            }
        }
    }
    let (locked_winner, locked_loser) = match matched.len() {
        0 => {
            return Err(fail(
                Some(winner_witnesses[0].node),
                format!(
                    "定位不到规则 `{}` / `{}` 与证书记录实例一致的见证绑定：条件绑定串侧或被调换（胜方节点 {}，败方节点 {}）",
                    edge.winner,
                    edge.loser,
                    winner_witnesses[0].node,
                    loser_witnesses[0].node
                ),
            ));
        }
        1 => matched[0],
        _ => {
            return Err(fail(
                Some(matched[0].0.node),
                format!(
                    "证书对规则 `{}` / `{}` 的记录实例同时匹配到 {} 组不同见证绑定：\
                     证书存在歧义，必须按绑定结构精确到一组见证（胜方节点 {}，败方节点 {}）",
                    edge.winner,
                    edge.loser,
                    matched.len(),
                    matched[0].0.node,
                    matched[0].1.node
                ),
            ));
        }
    };
    let winner_bindings = &locked_winner.bindings;
    let loser_bindings = &locked_loser.bindings;
    let pair_tag = format!(
        "（胜方节点 {}，败方节点 {}）",
        locked_winner.node, locked_loser.node
    );
    for (index, (record, template)) in edge.conditions.iter().zip(templates).enumerate() {
        let position = index + 1;
        if expression_key(&Expr::from(&record.template)) != expression_key(template) {
            return Err(fail(
                Some(locked_winner.node),
                format!("第 {position} 条条件的声明形式与环境规则声明不一致 {pair_tag}"),
            ));
        }
        let expected_instance = close_condition(template, winner_bindings, loser_bindings)
            .map_err(|error| {
                fail(
                    Some(locked_winner.node),
                    format!("第 {position} 条条件：{error} {pair_tag}"),
                )
            })?;
        if expression_key(&Expr::from(&record.instance)) != expression_key(&expected_instance) {
            return Err(fail(
                Some(locked_winner.node),
                format!("第 {position} 条条件按两侧绑定得到的形态与证书记录不一致 {pair_tag}"),
            ));
        }
        let evaluated = evaluate_arithmetic(env, &expected_instance).map_err(|error| {
            fail(
                Some(locked_winner.node),
                format!("第 {position} 条条件无法重算：{error} {pair_tag}"),
            )
        })?;
        let expected = std_deduce_kernel::builtin::truth_value(&evaluated);
        let recorded = record.holds.as_ref().copied();
        if recorded != expected {
            return Err(fail(
                Some(locked_winner.node),
                format!(
                    "第 {position} 条条件记录的真值与重算结果不一致（记录 {}，重算 {}）{pair_tag}",
                    match recorded {
                        Some(true) => "true",
                        Some(false) => "false",
                        None => "null",
                    },
                    match expected {
                        Some(true) => "true",
                        Some(false) => "false",
                        None => "null",
                    }
                ),
            ));
        }
    }
    // Reclassify the edge over every winner witness × loser witness pair, the
    // same way the reasoner does: a failed clause on any pair makes the edge
    // failed; otherwise an undecided clause on any pair makes it undecided.
    let mut edge_class = ConditionClass::Holds;
    for winner in &winner_witnesses {
        for loser in &loser_witnesses {
            let mut classes: Vec<ConditionClass> = Vec::new();
            for template in templates {
                let instance = close_condition(template, &winner.bindings, &loser.bindings)
                    .map_err(|error| fail(Some(winner.node), error))?;
                classes.push(classify_clause(env, &instance).map_err(|error| {
                    fail(Some(winner.node), format!("条件实例无法求值：{error}"))
                })?);
            }
            let pair_class = combine_clause_classes(&classes);
            edge_class = match (edge_class, pair_class) {
                (ConditionClass::Failed, _) | (_, ConditionClass::Failed) => ConditionClass::Failed,
                (ConditionClass::Undecided, _) | (_, ConditionClass::Undecided) => {
                    ConditionClass::Undecided
                }
                _ => ConditionClass::Holds,
            };
        }
    }
    Ok(edge_class)
}

/// Whether one winner rule covers one loser rule under the environment's
/// declared edges, recomputing each conditional edge from the cited witness
/// bindings. An unconditional edge covers the pair; a conditional one covers
/// only when every clause evaluates to true for this pair.
fn pair_covered(
    env: &Env,
    cert: &Certificate,
    conflict: &Conflict,
    winner_side: Side,
    winner_rule: &str,
    loser_rule: &str,
    graph: &PriorityGraph,
) -> Result<bool, String> {
    if !graph.is_effective(winner_rule, loser_rule) {
        return Ok(false);
    }
    let Some(declarations) = graph
        .declared
        .get(&(winner_rule.to_owned(), loser_rule.to_owned()))
    else {
        return Ok(false);
    };
    let template_lists = graph
        .templates
        .get(&(winner_rule.to_owned(), loser_rule.to_owned()));
    let (winner_prop, loser_prop) = match winner_side {
        Side::Left => (&conflict.left, &conflict.right),
        Side::Right => (&conflict.right, &conflict.left),
    };
    // An unconditional declaration covers the rule pair at the name level;
    // witness bindings are irrelevant to it, so a certificate that records
    // no rule-application nodes still checks. Only conditional declarations
    // need the cited bindings to be reclosed per witness pair.
    let unconditional = declarations.iter().enumerate().any(|(index, _)| {
        template_lists
            .and_then(|lists| lists.get(index))
            .is_none_or(|templates| templates.is_empty())
    });
    if unconditional {
        return Ok(true);
    }
    let winner_witnesses = side_witness_sets(env, cert, winner_prop, winner_rule)?;
    let loser_witnesses = side_witness_sets(env, cert, loser_prop, loser_rule)?;
    if winner_witnesses.is_empty() || loser_witnesses.is_empty() {
        return Err(format!(
            "定位不到规则 `{winner_rule}` / `{loser_rule}` 的见证节点：无法复核实例条件覆盖"
        ));
    }
    // Universal coverage: every winner witness instance must cover every loser
    // witness instance. The same rule firing under several bindings produces
    // several witness sets; each binding pair is judged independently.
    for winner in &winner_witnesses {
        for loser in &loser_witnesses {
            let mut covered = false;
            for (index, _edge) in declarations.iter().enumerate() {
                let templates = template_lists
                    .and_then(|lists| lists.get(index))
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                if templates.is_empty() {
                    covered = true;
                    break;
                }
                let mut all_true = true;
                for template in templates {
                    let instance = close_condition(template, &winner.bindings, &loser.bindings)?;
                    let evaluated = evaluate_arithmetic(env, &instance)
                        .map_err(|error| format!("条件实例无法求值：{error}"))?;
                    if std_deduce_kernel::builtin::truth_value(&evaluated) != Some(true) {
                        all_true = false;
                        break;
                    }
                }
                if all_true {
                    covered = true;
                    break;
                }
            }
            if !covered {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Whether every winner witness rule covers every loser witness rule.
fn side_covered(
    env: &Env,
    cert: &Certificate,
    conflict: &Conflict,
    winner_side: Side,
    winners: &[String],
    losers: &[String],
    graph: &PriorityGraph,
) -> Result<bool, String> {
    if winners.is_empty() || losers.is_empty() {
        return Ok(false);
    }
    for winner in winners {
        for loser in losers {
            if !pair_covered(env, cert, conflict, winner_side, winner, loser, graph)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Compare two lists of priority edges as multisets, independent of order.
///
/// The comparison key extends to the condition templates: two edges with the
/// same direction, origin and sources but different condition clauses are
/// distinct declarations, so swapping or dropping a clause must be caught.
/// The evaluated instance/holds records are not part of declaration identity;
/// they are rechecked per record.
fn same_edge_multiset(
    graph: &PriorityGraph,
    expected: &[PriorityEdge],
    actual: &[PriorityEdge],
) -> Result<bool, String> {
    if expected.len() != actual.len() {
        return Ok(false);
    }
    let mut expected_keys: Vec<String> = expected
        .iter()
        .map(|edge| {
            let templates = expected_templates(graph, edge);
            edge_declaration_key(edge, &templates)
        })
        .collect::<Result<_, _>>()?;
    let mut actual_keys: Vec<String> = actual
        .iter()
        .map(|edge| {
            let templates: Vec<Expr> = edge
                .conditions
                .iter()
                .map(|record| Expr::from(&record.template))
                .collect();
            edge_declaration_key(edge, &templates)
        })
        .collect::<Result<_, _>>()?;
    expected_keys.sort();
    actual_keys.sort();
    Ok(expected_keys == actual_keys)
}

/// Whether two edges declare the same order: direction, declaring module or
/// rule, clause and sources must match. The evaluated condition records are
/// not part of declaration identity; they are rechecked per record.
fn same_declaration(a: &PriorityEdge, b: &PriorityEdge) -> bool {
    a.winner == b.winner && a.loser == b.loser && a.origin == b.origin
}

/// The environment condition templates for the expected declaration matching
/// `edge`, aligned through the declaration position.
fn expected_templates(graph: &PriorityGraph, edge: &PriorityEdge) -> Vec<Expr> {
    let Some(declarations) = graph
        .declared
        .get(&(edge.winner.clone(), edge.loser.clone()))
    else {
        return Vec::new();
    };
    let Some(template_lists) = graph
        .templates
        .get(&(edge.winner.clone(), edge.loser.clone()))
    else {
        return Vec::new();
    };
    declarations
        .iter()
        .position(|declared| same_declaration(declared, edge))
        .and_then(|index| template_lists.get(index).cloned())
        .unwrap_or_default()
}

/// Serialize the declaration plus its sorted condition-template keys. The
/// evaluated instance and `holds` are deliberately excluded: they are
/// rechecked against the witness bindings, not compared as declaration
/// identity.
fn edge_declaration_key(edge: &PriorityEdge, templates: &[Expr]) -> Result<String, String> {
    let mut declaration = edge.clone();
    declaration.conditions = Vec::new();
    let mut key = serde_json::to_string(&declaration)
        .map_err(|error| format!("优先边无法序列化，不能比较：{error}"))?;
    let mut template_keys: Vec<String> = templates.iter().map(expression_key).collect();
    template_keys.sort();
    key.push('|');
    key.push_str(&template_keys.join(","));
    Ok(key)
}

/// Every environment fact whose declared type is a proposition, keyed by its
/// normalized form.
///
/// A `Fact` asserts a proposition; its identity decides whether it seeds a
/// derivation, exactly as in `Reasoner::assume_ledger_axioms`. A `Disputed`
/// fact asserts only what the other side claims, so it is not a proved
/// proposition and must not block a step here. `Axiom` declarations
/// (`axiom 假 : Prop`) only name a proposition constant and are skipped. The
/// kernel's inference decides the sort; the name is never guessed at.
fn environment_propositions(env: &Env) -> Result<BTreeMap<String, Expr>, CheckError> {
    let mut facts = BTreeMap::new();
    for fact in environment_facts(env)? {
        if !fact.identity.seeds_derivation() {
            continue;
        }
        facts.insert(fact.key, fact.proposition);
    }
    Ok(facts)
}

/// Does this node rebuild a rule step that has at least one `unless`?
///
/// Unknown rules and non-rule declarations return false here and are rejected
/// by Pass 2 with their own diagnostics. This scan decides whether the
/// conservative closure is needed at all.
fn node_has_unless(env: &Env, node: &Node) -> bool {
    let Node::RuleApplication { rule, .. } = node else {
        return false;
    };
    let Some(decl) = env.get(rule) else {
        return false;
    };
    matches!(&decl.kind, DeclKind::Rule(rule) if !rule.unlesses.is_empty())
}

/// Whether `proposition` is already proved, up to kernel conversion.
///
/// The normalized printed key is an exact fast path. Alpha- or eta-equivalent
/// facts have different printed keys, so a miss falls back to
/// [`convertible`]. A conversion error is a failed check, never a non-match.
fn proved_contains(
    env: &Env,
    proved: &BTreeMap<String, Expr>,
    proposition: &Expr,
) -> Result<bool, String> {
    let exact = key(env, proposition)?;
    if proved.contains_key(&exact) {
        return Ok(true);
    }
    for fact in proved.values() {
        if convertible(env, &Ctx::new(), fact, proposition)
            .map_err(|error| format!("无法判定阻断条件是否已成立：{error}"))?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The names of a rule's premise binders, as opened to `?name`.
///
/// Parameters are excluded: they are instantiated from the certificate's
/// `bindings`. Unnamed premises get the same generated `_p{i}` name the kernel
/// uses, so a reference to it is detected as well.
pub(crate) fn premise_binder_names(rule: &RuleDecl) -> BTreeSet<String> {
    let params: BTreeSet<&str> = rule.params.iter().map(|(name, _)| name.as_ref()).collect();
    rule.binder_names()
        .into_iter()
        .skip(rule.params.len())
        .map(|name| name.to_string())
        .filter(|name| !params.contains(name.as_str()))
        .collect()
}

/// The first premise binder an opened pattern mentions, if any.
pub(crate) fn mentioned_premise_binder(
    pattern: &Expr,
    premise_binders: &BTreeSet<String>,
) -> Option<String> {
    match pattern {
        Expr::Const(name) => name
            .strip_prefix('?')
            .filter(|binder| premise_binders.contains(*binder))
            .map(str::to_owned),
        Expr::Sort(_) | Expr::Var(_) | Expr::Num(_) | Expr::Date(_) => None,
        Expr::Pi {
            domain, codomain, ..
        } => mentioned_premise_binder(domain, premise_binders)
            .or_else(|| mentioned_premise_binder(codomain, premise_binders)),
        Expr::Lam { domain, body, .. } => mentioned_premise_binder(domain, premise_binders)
            .or_else(|| mentioned_premise_binder(body, premise_binders)),
        Expr::App { func, arg } => mentioned_premise_binder(func, premise_binders)
            .or_else(|| mentioned_premise_binder(arg, premise_binders)),
        Expr::Let { value, body, .. } => mentioned_premise_binder(value, premise_binders)
            .or_else(|| mentioned_premise_binder(body, premise_binders)),
        Expr::Sum { left, right } => mentioned_premise_binder(left, premise_binders)
            .or_else(|| mentioned_premise_binder(right, premise_binders)),
        Expr::Sigma { domain, body, .. } => mentioned_premise_binder(domain, premise_binders)
            .or_else(|| mentioned_premise_binder(body, premise_binders)),
        Expr::Inl(value) | Expr::Inr(value) | Expr::Fst(value) | Expr::Snd(value) => {
            mentioned_premise_binder(value, premise_binders)
        }
        Expr::Case { sum, left, right } => mentioned_premise_binder(sum, premise_binders)
            .or_else(|| mentioned_premise_binder(left, premise_binders))
            .or_else(|| mentioned_premise_binder(right, premise_binders)),
        Expr::Pair(first, second) => mentioned_premise_binder(first, premise_binders)
            .or_else(|| mentioned_premise_binder(second, premise_binders)),
    }
}

/// The proposition a node proves, if it proves one.
fn node_prop<'a>(cert: &'a Certificate, node: &'a Node) -> Option<&'a CertExpr> {
    match node {
        Node::Assumption { assumption } => cert
            .assumptions
            .get(*assumption)
            .map(|entry| &entry.proposition),
        Node::RuleApplication { conclusion, .. } => Some(conclusion),
        Node::InterpretationApplication { conclusion, .. } => Some(conclusion),
        Node::AxiomInstance { conclusion, .. } => Some(conclusion),
        Node::Gap { .. } => None,
    }
}

/// Which branch or witness one compound premise of a certificate step used.
enum SelectedChoice {
    Plain,
    Branch(usize),
    Witness(Expr),
}

/// Validate the `choices` array of one rule application and resolve one entry
/// per declared premise.
///
/// The checks are structural and independent of the premise nodes:
///
/// * every entry names a premise that exists, in range, at most once;
/// * a branch choice is accepted only for a disjunctive premise and names a
///   written branch;
/// * a witness choice is accepted only for an existential premise; the witness
///   must be closed, must typecheck against the premise's (instantiated)
///   domain type, and must be a concrete declared individual (`obj`) or an
///   integer literal — never an invented or compound term;
/// * every compound premise has exactly one entry, and plain premises have
///   none. A missing choice is a logical failure, never a default: the checker
///   cannot know which branch the reasoner used.
fn validate_premise_choices(
    env: &Env,
    rule: &str,
    declared: &RuleDecl,
    choices: &[PremiseChoice],
    binding: &BTreeMap<&str, Expr>,
    require_complete: bool,
) -> Result<Vec<SelectedChoice>, String> {
    let mut selected = (0..declared.premises.len())
        .map(|_| SelectedChoice::Plain)
        .collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    for choice in choices {
        let index = match choice {
            PremiseChoice::Branch { premise, .. } => *premise,
            PremiseChoice::Witness { premise, .. } => *premise,
        };
        if index >= declared.premises.len() {
            return Err(format!(
                "规则 `{rule}` 只有 {} 个前提，选择记录了不存在的第 {} 个前提",
                declared.premises.len(),
                index + 1
            ));
        }
        if !seen.insert(index) {
            return Err(format!(
                "规则 `{rule}` 的第 {} 个前提被多次选择：每个前提最多一条选择",
                index + 1
            ));
        }
        selected[index] = match (&declared.premises[index].kind, choice) {
            (PremiseKind::Plain(_), _) => {
                return Err(format!(
                    "规则 `{rule}` 的第 {} 个前提是普通命题，不能记录 branch/witness 选择",
                    index + 1
                ));
            }
            (PremiseKind::Or(branches), PremiseChoice::Branch { branch, .. }) => {
                if *branch >= branches.len() {
                    return Err(format!(
                        "规则 `{rule}` 的第 {} 个前提是析取，只有 {} 个分支，\
                         选择指向了不存在的第 {} 个分支",
                        index + 1,
                        branches.len(),
                        branch + 1
                    ));
                }
                SelectedChoice::Branch(*branch)
            }
            (PremiseKind::Or(_), PremiseChoice::Witness { .. }) => {
                return Err(format!(
                    "规则 `{rule}` 的第 {} 个前提是析取，只能记录 branch，不能记录 witness",
                    index + 1
                ));
            }
            (PremiseKind::Exists { .. }, PremiseChoice::Witness { witness, .. }) => {
                let witness = Expr::from(witness);
                if !is_closed(&witness) {
                    return Err(format!(
                        "规则 `{rule}` 的第 {} 个前提的存在见证不是闭合项",
                        index + 1
                    ));
                }
                if !is_declared_individual(env, &witness) {
                    return Err(format!(
                        "规则 `{rule}` 的第 {} 个前提的见证 `{}` 不是已声明个体：\
                         存在见证必须是环境中声明的 `obj` 常量，或 `Int` 域上的整数字面量，\
                         不能是凭空写的项",
                        index + 1,
                        print_expr(&witness)
                    ));
                }
                let OpenPremise::Exists { domain, .. } = declared.open_premise(index) else {
                    return Err(format!(
                        "规则 `{rule}` 的第 {} 个前提的声明形式不是存在量词",
                        index + 1
                    ));
                };
                let domain = close_pattern(&domain, binding);
                kernel_check::check(env, &Ctx::new(), &witness, &domain).map_err(|error| {
                    format!(
                        "规则 `{rule}` 的第 {} 个前提的见证 `{}` 不属于存在量词的域 `{}`：{error}",
                        index + 1,
                        print_expr(&witness),
                        print_expr(&domain)
                    )
                })?;
                SelectedChoice::Witness(witness)
            }
            (PremiseKind::Exists { .. }, PremiseChoice::Branch { .. }) => {
                return Err(format!(
                    "规则 `{rule}` 的第 {} 个前提是存在量词，只能记录 witness，不能记录 branch",
                    index + 1
                ));
            }
        };
    }
    if require_complete {
        for (index, premise) in declared.premises.iter().enumerate() {
            if matches!(
                premise.kind,
                PremiseKind::Or(_) | PremiseKind::Exists { .. }
            ) && !seen.contains(&index)
            {
                return Err(format!(
                    "规则 `{rule}` 的第 {} 个前提是{}，本步没有记录选择（branch/witness）：\
                     复合前提的选取必须显式记录，校验器不替作者猜一个",
                    index + 1,
                    match premise.kind {
                        PremiseKind::Or(_) => "析取",
                        PremiseKind::Exists { .. } => "存在量词",
                        PremiseKind::Plain(_) => unreachable!(),
                    }
                ));
            }
        }
    }
    Ok(selected)
}

/// Whether the entry at `index` of one gap candidate list is
/// kernel-equivalent to `expected`.
fn candidate_item_matches(
    env: &Env,
    list: &[CertExpr],
    index: usize,
    expected: &Expr,
) -> Result<bool, String> {
    let Some(item) = list.get(index) else {
        return Ok(false);
    };
    Ok(key(env, &Expr::from(item))? == key(env, expected)?)
}

/// Whether a witness term names a concrete, declared individual.
///
/// A witness is a value the certificate records and another party can audit.
/// Only an `obj` declaration or an exact integer literal qualifies: a bare
/// constant that is not an object (a predicate, a rule, an undefined name) or
/// a compound application would silently invent an individual.
fn is_declared_individual(env: &Env, witness: &Expr) -> bool {
    match witness {
        Expr::Num(_) => true,
        Expr::Const(name) => matches!(
            env.get(name).map(|declaration| &declaration.kind),
            Some(DeclKind::Obj)
        ),
        _ => false,
    }
}

/// Substitute the `?parameter` constants of an opened rule expression.
///
/// Rule declarations are opened by the kernel with `?<binder>` constants for
/// the variables in scope (see [`std_deduce_kernel::env::RuleDecl`]). Only
/// parameters have bindings. A constant that is not a bound parameter is left
/// alone; the caller rejects premise binders before reaching this function,
/// and any other mismatch is caught by the ordinary proposition comparison.
fn close_pattern(pattern: &Expr, binding: &BTreeMap<&str, Expr>) -> Expr {
    match pattern {
        Expr::Const(n) => match n.strip_prefix('?') {
            Some(parameter) => binding
                .get(parameter)
                .cloned()
                .unwrap_or_else(|| pattern.clone()),
            None => pattern.clone(),
        },
        Expr::Sort(_) | Expr::Var(_) | Expr::Num(_) | Expr::Date(_) => pattern.clone(),
        Expr::Pi {
            name,
            domain,
            codomain,
        } => Expr::Pi {
            name: name.clone(),
            domain: Box::new(close_pattern(domain, binding)),
            codomain: Box::new(close_pattern(codomain, binding)),
        },
        Expr::Lam { name, domain, body } => Expr::Lam {
            name: name.clone(),
            domain: Box::new(close_pattern(domain, binding)),
            body: Box::new(close_pattern(body, binding)),
        },
        Expr::App { func, arg } => Expr::App {
            func: Box::new(close_pattern(func, binding)),
            arg: Box::new(close_pattern(arg, binding)),
        },
        Expr::Let { name, value, body } => Expr::Let {
            name: name.clone(),
            value: Box::new(close_pattern(value, binding)),
            body: Box::new(close_pattern(body, binding)),
        },
        Expr::Sum { left, right } => Expr::Sum {
            left: Box::new(close_pattern(left, binding)),
            right: Box::new(close_pattern(right, binding)),
        },
        Expr::Sigma { name, domain, body } => Expr::Sigma {
            name: name.clone(),
            domain: Box::new(close_pattern(domain, binding)),
            body: Box::new(close_pattern(body, binding)),
        },
        Expr::Inl(value) => Expr::Inl(Box::new(close_pattern(value, binding))),
        Expr::Inr(value) => Expr::Inr(Box::new(close_pattern(value, binding))),
        Expr::Case { sum, left, right } => Expr::Case {
            sum: Box::new(close_pattern(sum, binding)),
            left: Box::new(close_pattern(left, binding)),
            right: Box::new(close_pattern(right, binding)),
        },
        Expr::Pair(first, second) => Expr::Pair(
            Box::new(close_pattern(first, binding)),
            Box::new(close_pattern(second, binding)),
        ),
        Expr::Fst(pair) => Expr::Fst(Box::new(close_pattern(pair, binding))),
        Expr::Snd(pair) => Expr::Snd(Box::new(close_pattern(pair, binding))),
    }
}

/// A comparison key that is stable under kernel definitional unfolding.
pub(crate) fn key(env: &Env, expression: &Expr) -> Result<String, String> {
    normalize(env, &Ctx::new(), expression)
        .map(|normalized| expression_key(&normalized))
        .map_err(|error| format!("规范化命题失败，无法比较：{error}"))
}

#[cfg(test)]
mod tests {
    use super::MAX_CONFLICT_COMPARISONS;

    #[test]
    fn the_comparison_budget_is_enforced_before_any_pair_is_compared() {
        let at_bound =
            super::conflict_comparison_budget(1000, 1000).expect("a scan at the bound is allowed");
        assert_eq!(at_bound, MAX_CONFLICT_COMPARISONS);
        let error = super::conflict_comparison_budget(1001, 1000)
            .expect_err("one pair over the bound is refused");
        assert!(error.node.is_none(), "the bound is not a node's fault");
        assert!(
            error
                .message
                .contains(&MAX_CONFLICT_COMPARISONS.to_string()),
            "{error}"
        );
        assert!(error.message.contains("1001"), "{error}");
        assert!(error.message.contains("1000"), "{error}");
        let overflow = super::conflict_comparison_budget(usize::MAX, 2)
            .expect_err("an overflowing product is refused");
        assert!(overflow.message.contains("溢出"), "{overflow}");
    }
}
