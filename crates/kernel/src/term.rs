//! Terms and types.
//!
//! Representation: locally nameless. Bound variables are de Bruijn indices
//! counting binders outward; every free name is a constant resolved through
//! `Env`. Indices make weakening and substitution correct by construction,
//! and they keep this file small enough to audit in one sitting.

use std::fmt;
use std::rc::Rc;

pub type Name = Rc<str>;
pub type Level = u32;

/// Convenience constructors for names, so call sites stay readable.
pub fn name(s: impl AsRef<str>) -> Name {
    Rc::from(s.as_ref())
}

/// An expression (or type; the kernel draws no distinction).
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// A universe. `Sort 0` is `Prop`, `Sort 1` is `Type`, `Sort 2` is `Type 1`...
    Sort(Level),
    /// A bound variable, by de Bruijn index counting binders outward.
    Var(usize),
    /// A constant, resolved from the environment.
    Const(Name),
    /// An exact integer literal. Its type is the built-in `Int`; the built-in
    /// arithmetic in [`crate::builtin`] evaluates over these, and an `i64`
    /// overflow is an error rather than a wraparound. There is no floating
    /// point in the kernel.
    Num(i64),
    /// A calendar day, written `d"YYYY-MM-DD"`. Its type is the built-in sort
    /// `Date`; the built-in date operations in [`crate::builtin`] evaluate over
    /// these, and a result outside `1900-01-01..=9999-12-31` is an error. The
    /// value is always a real day: [`crate::date::Date::parse`] is the only
    /// constructor that accepts untrusted input. It is a *term*, never a
    /// conversion of a string, an integer or the system clock.
    Date(crate::date::Date),
    /// `Pi (x : A) B` — dependent function space. `name = None` means the
    /// binder is anonymous, which is what `A → B` elaborates to.
    Pi {
        name: Option<Name>,
        domain: Box<Expr>,
        codomain: Box<Expr>,
    },
    /// `fun x : A => body`
    Lam {
        name: Option<Name>,
        domain: Box<Expr>,
        body: Box<Expr>,
    },
    /// `f a`
    App { func: Box<Expr>, arg: Box<Expr> },
    /// `let x := v; body` — kept for printing, zeta-reduced by the kernel.
    Let {
        name: Option<Name>,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// `Sum A B` — disjoint union. Introduced by [`Expr::Inl`] and
    /// [`Expr::Inr`], eliminated by [`Expr::Case`].
    Sum { left: Box<Expr>, right: Box<Expr> },
    /// `Sigma (x : A) B` — dependent pair type. Introduced by [`Expr::Pair`],
    /// eliminated by [`Expr::Fst`] and [`Expr::Snd`]. `name = None` is an
    /// anonymous pair, which is what `A × B` elaborates to.
    Sigma {
        name: Option<Name>,
        domain: Box<Expr>,
        body: Box<Expr>,
    },
    /// `inl a` — left injection into a [`Expr::Sum`].
    Inl(Box<Expr>),
    /// `inr b` — right injection into a [`Expr::Sum`].
    Inr(Box<Expr>),
    /// `case s of inl x => l x | inr y => r y`; `left` and `right` are the
    /// two branch lambdas. A `case` over `inl a` reduces to `l a`, one over
    /// `inr b` to `r b`.
    Case {
        sum: Box<Expr>,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// `(a, b)` — dependent pair of type [`Expr::Sigma`].
    Pair(Box<Expr>, Box<Expr>),
    /// `fst p` — the first component of a [`Expr::Pair`].
    Fst(Box<Expr>),
    /// `snd p` — the second component of a [`Expr::Pair`].
    Snd(Box<Expr>),
}

impl Expr {
    pub fn sort(l: Level) -> Expr {
        Expr::Sort(l)
    }
    pub fn var(i: usize) -> Expr {
        Expr::Var(i)
    }
    pub fn constant(n: impl AsRef<str>) -> Expr {
        Expr::Const(name(n))
    }
    pub fn num(value: i64) -> Expr {
        Expr::Num(value)
    }
    pub fn app(f: Expr, a: Expr) -> Expr {
        Expr::App {
            func: Box::new(f),
            arg: Box::new(a),
        }
    }
    pub fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
        args.into_iter().fold(f, Expr::app)
    }
    pub fn pi(domain: Expr, codomain: Expr) -> Expr {
        Expr::Pi {
            name: None,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }
    pub fn forall(n: impl AsRef<str>, domain: Expr, codomain: Expr) -> Expr {
        Expr::Pi {
            name: Some(name(n)),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }
    pub fn lam(n: impl AsRef<str>, domain: Expr, body: Expr) -> Expr {
        Expr::Lam {
            name: Some(name(n)),
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }
    /// `Sum A B`.
    pub fn sum(left: Expr, right: Expr) -> Expr {
        Expr::Sum {
            left: Box::new(left),
            right: Box::new(right),
        }
    }
    /// `Sigma (x : A) B`.
    pub fn sigma(n: impl AsRef<str>, domain: Expr, body: Expr) -> Expr {
        Expr::Sigma {
            name: Some(name(n)),
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }
    /// `inl a`.
    pub fn inl(value: Expr) -> Expr {
        Expr::Inl(Box::new(value))
    }
    /// `inr b`.
    pub fn inr(value: Expr) -> Expr {
        Expr::Inr(Box::new(value))
    }
    /// `case s of l | r`, where `l` and `r` are branch lambdas.
    pub fn case(sum: Expr, left: Expr, right: Expr) -> Expr {
        Expr::Case {
            sum: Box::new(sum),
            left: Box::new(left),
            right: Box::new(right),
        }
    }
    /// `(a, b)`.
    pub fn pair(first: Expr, second: Expr) -> Expr {
        Expr::Pair(Box::new(first), Box::new(second))
    }
    /// `fst p`.
    pub fn fst(pair: Expr) -> Expr {
        Expr::Fst(Box::new(pair))
    }
    /// `snd p`.
    pub fn snd(pair: Expr) -> Expr {
        Expr::Snd(Box::new(pair))
    }

    /// The head constant of an atom such as `侵害 张三 建房`, if any.
    pub fn head_const(&self) -> Option<Name> {
        match self {
            Expr::Const(n) => Some(n.clone()),
            Expr::App { func, .. } => func.head_const(),
            _ => None,
        }
    }
}

/// Lift every free variable at depth `cutoff` or deeper by `d`.
///
/// `cutoff` is the number of binders crossed. A variable with index below the
/// cutoff is bound and must not move.
pub fn shift(e: &Expr, d: isize, cutoff: usize) -> Expr {
    match e {
        Expr::Sort(_) | Expr::Const(_) | Expr::Num(_) | Expr::Date(_) => e.clone(),
        Expr::Var(i) => {
            if *i < cutoff {
                e.clone()
            } else {
                let n = (*i as isize + d) as usize;
                Expr::Var(n)
            }
        }
        Expr::Pi {
            name,
            domain,
            codomain,
        } => Expr::Pi {
            name: name.clone(),
            domain: Box::new(shift(domain, d, cutoff)),
            codomain: Box::new(shift(codomain, d, cutoff + 1)),
        },
        Expr::Lam { name, domain, body } => Expr::Lam {
            name: name.clone(),
            domain: Box::new(shift(domain, d, cutoff)),
            body: Box::new(shift(body, d, cutoff + 1)),
        },
        Expr::App { func, arg } => Expr::App {
            func: Box::new(shift(func, d, cutoff)),
            arg: Box::new(shift(arg, d, cutoff)),
        },
        Expr::Let { name, value, body } => Expr::Let {
            name: name.clone(),
            value: Box::new(shift(value, d, cutoff)),
            body: Box::new(shift(body, d, cutoff + 1)),
        },
        Expr::Sum { left, right } => Expr::Sum {
            left: Box::new(shift(left, d, cutoff)),
            right: Box::new(shift(right, d, cutoff)),
        },
        Expr::Sigma { name, domain, body } => Expr::Sigma {
            name: name.clone(),
            domain: Box::new(shift(domain, d, cutoff)),
            body: Box::new(shift(body, d, cutoff + 1)),
        },
        Expr::Inl(value) => Expr::Inl(Box::new(shift(value, d, cutoff))),
        Expr::Inr(value) => Expr::Inr(Box::new(shift(value, d, cutoff))),
        Expr::Case { sum, left, right } => Expr::Case {
            sum: Box::new(shift(sum, d, cutoff)),
            left: Box::new(shift(left, d, cutoff)),
            right: Box::new(shift(right, d, cutoff)),
        },
        Expr::Pair(first, second) => Expr::Pair(
            Box::new(shift(first, d, cutoff)),
            Box::new(shift(second, d, cutoff)),
        ),
        Expr::Fst(pair) => Expr::Fst(Box::new(shift(pair, d, cutoff))),
        Expr::Snd(pair) => Expr::Snd(Box::new(shift(pair, d, cutoff))),
    }
}

/// Replace `Var j` in `e` by `s`, decrementing indices above `j`.
///
/// `s` is taken to live in the same context as `e` at the point of
/// replacement; entering a binder shifts it by one and raises the target.
pub fn subst(e: &Expr, j: usize, s: &Expr) -> Expr {
    match e {
        Expr::Sort(_) | Expr::Const(_) | Expr::Num(_) | Expr::Date(_) => e.clone(),
        Expr::Var(i) => {
            if *i == j {
                s.clone()
            } else if *i > j {
                Expr::Var(*i - 1)
            } else {
                Expr::Var(*i)
            }
        }
        Expr::Pi {
            name,
            domain,
            codomain,
        } => Expr::Pi {
            name: name.clone(),
            domain: Box::new(subst(domain, j, s)),
            codomain: Box::new(subst(codomain, j + 1, &shift(s, 1, 0))),
        },
        Expr::Lam { name, domain, body } => Expr::Lam {
            name: name.clone(),
            domain: Box::new(subst(domain, j, s)),
            body: Box::new(subst(body, j + 1, &shift(s, 1, 0))),
        },
        Expr::App { func, arg } => Expr::App {
            func: Box::new(subst(func, j, s)),
            arg: Box::new(subst(arg, j, s)),
        },
        Expr::Let { name, value, body } => Expr::Let {
            name: name.clone(),
            value: Box::new(subst(value, j, s)),
            body: Box::new(subst(body, j + 1, &shift(s, 1, 0))),
        },
        Expr::Sum { left, right } => Expr::Sum {
            left: Box::new(subst(left, j, s)),
            right: Box::new(subst(right, j, s)),
        },
        Expr::Sigma { name, domain, body } => Expr::Sigma {
            name: name.clone(),
            domain: Box::new(subst(domain, j, s)),
            body: Box::new(subst(body, j + 1, &shift(s, 1, 0))),
        },
        Expr::Inl(value) => Expr::Inl(Box::new(subst(value, j, s))),
        Expr::Inr(value) => Expr::Inr(Box::new(subst(value, j, s))),
        Expr::Case { sum, left, right } => Expr::Case {
            sum: Box::new(subst(sum, j, s)),
            left: Box::new(subst(left, j, s)),
            right: Box::new(subst(right, j, s)),
        },
        Expr::Pair(first, second) => {
            Expr::Pair(Box::new(subst(first, j, s)), Box::new(subst(second, j, s)))
        }
        Expr::Fst(pair) => Expr::Fst(Box::new(subst(pair, j, s))),
        Expr::Snd(pair) => Expr::Snd(Box::new(subst(pair, j, s))),
    }
}

/// Beta: put `arg` in for the outermost binder of `body`.
pub fn instantiate(body: &Expr, arg: &Expr) -> Expr {
    subst(body, 0, arg)
}

/// Instantiate a telescope body with one value per binder, outermost binder
/// first.
///
/// `body` is written in the context of `values.len()` binders, so the
/// outermost binder has de Bruijn index `values.len() - 1` and the innermost
/// has index `0`. Substituting the outermost binder first leaves the inner
/// indices unchanged, so the values are consumed in the same order they are
/// listed. Every value must be closed: a value that mentions one of the
/// telescope's binders would be a capture, and the callers refuse it before
/// reaching here.
pub fn instantiate_telescope(body: &Expr, values: &[Expr]) -> Expr {
    let mut result = body.clone();
    for (position, value) in values.iter().enumerate() {
        let index = values.len() - 1 - position;
        result = subst(&result, index, value);
    }
    result
}

/// True when no variable is free at the top level.
pub fn is_closed(e: &Expr) -> bool {
    free_vars(e, 0).is_empty()
}

/// Indices that are free at depth `depth`.
pub fn free_vars(e: &Expr, depth: usize) -> Vec<usize> {
    fn go(e: &Expr, depth: usize, out: &mut Vec<usize>) {
        match e {
            Expr::Sort(_) | Expr::Const(_) | Expr::Num(_) | Expr::Date(_) => {}
            Expr::Var(i) => {
                if *i >= depth {
                    out.push(*i - depth);
                }
            }
            Expr::Pi {
                domain, codomain, ..
            } => {
                go(domain, depth, out);
                go(codomain, depth + 1, out);
            }
            Expr::Lam { domain, body, .. } => {
                go(domain, depth, out);
                go(body, depth + 1, out);
            }
            Expr::App { func, arg } => {
                go(func, depth, out);
                go(arg, depth, out);
            }
            Expr::Let { value, body, .. } => {
                go(value, depth, out);
                go(body, depth + 1, out);
            }
            Expr::Sum { left, right } => {
                go(left, depth, out);
                go(right, depth, out);
            }
            Expr::Sigma { domain, body, .. } => {
                go(domain, depth, out);
                go(body, depth + 1, out);
            }
            Expr::Inl(value) | Expr::Inr(value) | Expr::Fst(value) | Expr::Snd(value) => {
                go(value, depth, out)
            }
            Expr::Case { sum, left, right } => {
                go(sum, depth, out);
                go(left, depth, out);
                go(right, depth, out);
            }
            Expr::Pair(first, second) => {
                go(first, depth, out);
                go(second, depth, out);
            }
        }
    }
    let mut out = Vec::new();
    go(e, depth, &mut out);
    out
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", crate::pretty::print_expr(self))
    }
}
