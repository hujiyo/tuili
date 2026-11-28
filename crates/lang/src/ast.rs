//! AST for the surface language, before elaboration.

use std::fmt;

use std_deduce_kernel::{Burden, FactIdentity, InterpretationDirection, Standard};

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    /// `Prop`
    Prop,
    /// `Type` or `Type n`
    Type(Option<u32>),
    /// A variable or constant, resolved later.
    Ident(String),
    /// An exact integer literal, `5000` or `-5000`. Its kernel form is
    /// `Expr::Num`, typed by the built-in `Int`; the `+ - *` operators of the
    /// surface syntax elaborate to the built-in `add` / `sub` / `mul` / `neg`
    /// constants, so the parser needs no operator node.
    Num(i64),
    /// A calendar-day literal `d"YYYY-MM-DD"`. Its kernel form is
    /// `Expr::Date`, typed by the built-in sort `Date`. The value is already a
    /// real day: the lexer refused impossible dates at the literal's position.
    Date(std_deduce_kernel::Date),
    /// `∀ (x : A), B` or `A → B`
    Pi {
        name: Option<String>,
        domain: Box<Term>,
        codomain: Box<Term>,
    },
    /// `fun (x : A) => body`
    Lam {
        name: String,
        domain: Box<Term>,
        body: Box<Term>,
    },
    /// `f a`
    App(Box<Term>, Box<Term>),
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

/// A top-level declaration.
#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    /// `import cn.constitution` — the named namespace must already be loaded.
    /// Imports appear before the namespace and every declaration. The import
    /// carries no version: the lock file fixes versions.
    Import(String),
    /// `namespace cn.constitution` — the first non-import item of a module
    /// file. Every declaration name and every reference to a declaration in
    /// that file is then required to carry the namespace prefix.
    Namespace(String),
    /// `sort 公民`
    Sort {
        name: String,
        source: Option<SourceSpec>,
    },
    /// `obj 张三 : 公民` — an individual. Individuals are constants of a
    /// declared sort, kept distinct from predicates so that a typo cannot
    /// quietly become a new individual.
    Obj {
        name: String,
        ty: Term,
        source: Option<SourceSpec>,
    },
    /// `pred 侵害 : 公民 → 行为 → Prop`
    ///
    /// The position is recorded so a name clash with an earlier declaration
    /// (for example a `def` of the same name) is reported at this line.
    Pred {
        name: String,
        ty: Term,
        source: Option<SourceSpec>,
        line: usize,
        col: usize,
    },
    /// `axiom 张三是公民 : 公民 张三`
    ///
    /// The elaborated type decides what the declaration is: a proposition is
    /// a fact and carries an identity (written `identity <keyword>` or
    /// defaulted from the file); anything else only names a constant.
    Axiom {
        name: String,
        ty: Term,
        source: Option<SourceSpec>,
        identity: Option<FactIdentity>,
        /// `occurred_at <YYYY-MM-DD>`: the day the fact occurred. Only an
        /// `axiom` that elaborates to a proposition (a fact) may carry one.
        occurred_at: Option<String>,
        /// `occurred_in <CODE>`: where the fact occurred.
        occurred_in: Option<String>,
    },
    /// `def 合法搜查 := ... : T`
    ///
    /// The position is recorded because a definition is elaborated and
    /// kernel-checked after the item is parsed; those load errors still have
    /// to point at this declaration instead of at the file as a whole.
    Def {
        name: String,
        ty: Term,
        body: Term,
        source: Option<SourceSpec>,
        line: usize,
        col: usize,
    },
    /// A defeasible rule, the centre of the system.
    Rule {
        name: String,
        params: Vec<(String, Term)>,
        premises: Vec<Premise>,
        conclusion: Term,
        defeaters: Vec<Defeater>,
        /// `guard (le a 5000)` clauses, in declaration order. Every guard must
        /// hold for the instance to fire; see [`Guard`].
        guards: Vec<Guard>,
        sources: Vec<SourceSpec>,
        /// The scope clauses written on this rule. Missing fields are filled
        /// from the containing pack's manifest by the loader; the parser only
        /// records what was written.
        scope: ScopeSpec,
        /// `revision <标识>`: the historical-version group this rule belongs
        /// to. `None` means the rule declared none. The clause's position is
        /// kept because the group checks run after the whole file is in the
        /// environment, and their errors must point at the clause to fix.
        revision: Option<Revision>,
        /// `burden claimant|respondent|court`: who must prove the positive
        /// requirements. `None` means the file declared nothing; the parser
        /// never substitutes a default.
        burden: Option<Burden>,
        /// `standard preponderance|clear_and_convincing|beyond_reasonable_doubt`.
        standard: Option<Standard>,
        /// `exception_burden …`: who must prove every `unless` of this rule.
        exception_burden: Option<Burden>,
        /// `exception_standard …`: the standard for every `unless` of this rule.
        exception_standard: Option<Standard>,
        /// `carry_occurrence`: the rule's conclusion inherits the event
        /// times/places of the premise facts it references. Written as a bare
        /// keyword clause on its own line; absent means off, and nothing
        /// inherits through this rule.
        carry_occurrence: bool,
    },
    /// `interpret 解释A : P → Q` followed by a required `direction` line and
    /// at least one `source` line. Both sides must be propositions; the
    /// declaration is recorded as a constant that the reasoner applies only
    /// when the query explicitly enables it.
    Interpretation {
        name: String,
        from: Term,
        to: Term,
        direction: InterpretationDirection,
        sources: Vec<SourceSpec>,
    },
    /// `contrary 该批准 不该批准` — a declared incompatibility between two
    /// predicates. The system does not infer it from the names.
    Contrary {
        left: String,
        right: String,
        source: Option<SourceSpec>,
    },
    /// `unique 应适用 1` — argument 1 (one-based) is single-valued: two facts
    /// that differ there and agree elsewhere cannot both hold.
    Unique {
        pred: String,
        index: usize,
        source: Option<SourceSpec>,
    },
    /// `within` 声明：`territory CN-HN within CN` / `jurisdiction CN-HN within CN`.
    ///
    /// The child code lies within the parent code in the written dimension.
    /// The relation is declared, never inferred from a `-`-separated prefix;
    /// the loader rejects a reflexive, repeated or cyclic declaration. `dimension`
    /// is the written keyword (`jurisdiction` or `territory`).
    Within {
        /// The written dimension keyword.
        dimension: String,
        /// The narrower code.
        child: String,
        /// The wider code.
        parent: String,
    },
    /// `open 重大` — marks a declared predicate as an open concept.
    ///
    /// The target is resolved by the loader against the completed environment,
    /// so it may be declared later in the same file. The source position is
    /// recorded here because that check happens after the whole file is read
    /// and its errors still have to point at this declaration.
    Open {
        pred: String,
        line: usize,
        col: usize,
    },
    /// `risk 刑事 故意伤害` — marks a declared predicate as belonging to a
    /// risk theme.
    ///
    /// Like [`Item::Open`], the target is resolved by the loader against the
    /// completed environment, so it may be declared later in the same file; the
    /// source position is recorded because that check runs after the whole file
    /// is read. The theme is written as one of the fixed keywords and names a
    /// declared decision, not a word the system guessed from the predicate's
    /// spelling.
    Risk {
        theme: String,
        pred: String,
        line: usize,
        col: usize,
    },
    /// `priority a.r over b.r source …` — a provenance-carrying priority: the
    /// winner outranks the loser. A module (a file with a namespace) is the
    /// only place that may assert one; the declaring namespace is part of the
    /// claim.
    Priority {
        winner: String,
        loser: String,
        sources: Vec<SourceSpec>,
        /// Optional instance conditions (`when <comparison>` clauses), in
        /// declaration order. Several clauses are conjunctive. Empty is the
        /// unconditional name-level edge.
        conditions: Vec<PriorityCondition>,
    },
    /// `#check term`
    Check(Term),
    /// `#why prop` — derive it and show the tree.
    Why(Term),
    /// `#gap prop` — derive it and show what is missing.
    Gap(Term),
    /// `#proposition prop` — check that the term is a proposition. This does
    /// not prove the proposition.
    Proposition(Term),
    /// `#show name` — print a declaration.
    Show(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Premise {
    pub name: Option<String>,
    pub kind: PremiseKind,
}

/// The surface form of one rule premise.
///
/// Multiple `premise` lines of a rule are still conjoined. A disjunctive
/// premise `P or Q` requires one of its branches; an existential premise
/// `exists x : T, P x` requires some declared individual of type `T` as a
/// witness. Both are parsed here, before elaboration.
#[derive(Debug, Clone, PartialEq)]
pub enum PremiseKind {
    /// A plain proposition.
    Plain(Term),
    /// `P or Q [or R …]`: the branches are a flat list of two or more.
    Or(Vec<Term>),
    /// `exists x : T, P x`: one named witness binder, whose scope is the body
    /// only. Nested quantifiers are refused by the parser.
    Exists {
        binder: String,
        domain: Term,
        body: Term,
    },
}

/// One `guard` clause of a rule: a comparison that must hold for the instance.
///
/// A guard is an *instance condition*, not a premise: it is judged by
/// evaluating the comparison against the values the instance binds, and all
/// guards of one rule hold conjunctively. It may mention the rule's parameters
/// or a closed term, never a premise binder or an unbound name.
///
/// The source position is recorded because those checks run after the rule
/// block is parsed (the binders are only complete then) and the rejection must
/// still point at the clause that has to be fixed.
#[derive(Debug, Clone, PartialEq)]
pub struct Guard {
    pub term: Term,
    pub line: usize,
    pub col: usize,
}

/// The scope clauses written on one rule:
/// `effective <YYYY-MM-DD>`, `repealed <YYYY-MM-DD>`, `jurisdiction <CODE>`,
/// `territory <CODE>`.
///
/// The parser only records the raw values; dates and codes are validated when
/// the theory is loaded. `repealed` maps to the exclusive end of the range.
/// This is metadata, not applicability: nothing filters rules by it here.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct ScopeSpec {
    /// First day the rule is in force (inclusive).
    pub effective_from: Option<String>,
    /// First day the rule is no longer in force (exclusive).
    pub effective_to: Option<String>,
    pub jurisdiction: Option<String>,
    pub territory: Option<String>,
}

/// One `revision <标识>` clause: the historical-version group a rule belongs to.
///
/// Rules that write the same identifier under the same namespace are versions
/// of one provision (for example the 1997 and 2021 versions of an article).
/// Grouping is a declaration, never an inference: the language layer does not
/// derive it from rule names, provision numbers or sources. The clause's
/// position is recorded so the load-time group checks can point at the clause
/// that has to be fixed.
#[derive(Debug, Clone, PartialEq)]
pub struct Revision {
    /// The group identifier, exactly as written.
    pub id: String,
    /// 1-based source line of the `revision` keyword.
    pub line: usize,
    /// 1-based source column of the `revision` keyword.
    pub col: usize,
}

impl ScopeSpec {
    /// Whether any scope clause was written.
    pub fn is_empty(&self) -> bool {
        self.effective_from.is_none()
            && self.effective_to.is_none()
            && self.jurisdiction.is_none()
            && self.territory.is_none()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Defeater {
    /// `unless P` — the rule cannot fire when P holds.
    Unless(Term),
    /// `defeated_by 规则名 [when 比较]` — explicit rule-vs-rule conflict
    /// resolution, optionally narrowed to a witness pair by an instance
    /// condition.
    By(String, Vec<PriorityCondition>),
    /// `prefer 规则名 [when 比较]` — this rule wins over a competitor,
    /// optionally narrowed by an instance condition.
    Prefer(String, Vec<PriorityCondition>),
}

/// One instance condition attached to a priority edge: a built-in comparison
/// over the winner-side and loser-side parameters (`w.<p>` / `l.<q>`).
#[derive(Debug, Clone, PartialEq)]
pub struct PriorityCondition {
    pub term: Term,
    pub line: usize,
    pub col: usize,
}

/// A provenance annotation, parsed from
/// `source text "宪法" locator "第三十九条"`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct SourceSpec {
    /// The file or instrument name.
    pub text: String,
    /// The article or section within `text`.
    pub locator: String,
    pub version: String,
    pub effective: Option<String>,
    /// The quoted wording of the provision.
    pub quote: String,
    pub url: String,
    pub jurisdiction: String,
    pub retrieved_at: String,
    pub hash: String,
    /// Why we formalised the source this way, when that is not obvious.
    pub note: String,
}
