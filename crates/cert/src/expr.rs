//! Certificate expressions.
//!
//! [`CertExpr`] is the serialized form of a kernel expression. Its JSON shape
//! is part of the certificate format version: `kind` tags and field names are
//! frozen for the version in which they were introduced.

use std::fmt;

use serde::de::Error as DeError;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use std_deduce_kernel::{Date, Expr};

/// A calendar-day value in a certificate expression.
///
/// The wire form is the canonical `YYYY-MM-DD` string, and it is validated on
/// the way in: a certificate that writes an impossible day (`2020-02-30`), a
/// loose shape (`2020-5-6`) or a day outside `1900-01-01..=9999-12-31` is
/// refused at parse time. Reading a certificate can therefore never invent a
/// date the kernel would have to refuse later, and there is no conversion from
/// a string or a number into a date anywhere in the format.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CertDate(Date);

impl CertDate {
    /// Wrap a date the kernel already validated.
    pub fn new(date: Date) -> Self {
        CertDate(date)
    }

    /// Parse one `YYYY-MM-DD` day, refusing an invalid or out-of-range value.
    pub fn parse(value: &str) -> std::result::Result<Self, String> {
        Date::parse(value).map(CertDate)
    }

    /// The kernel value.
    pub fn date(self) -> Date {
        self.0
    }
}

impl fmt::Display for CertDate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.to_iso())
    }
}

impl Serialize for CertDate {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0.to_iso())
    }
}

impl<'de> Deserialize<'de> for CertDate {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = String::deserialize(deserializer)?;
        CertDate::parse(&value).map_err(serde::de::Error::custom)
    }
}

/// A certificate expression.
///
/// Semantics match [`Expr`]: `Var` is a de Bruijn index counting binders
/// outward, and binder names are presentational metadata. The conversion is
/// structural; it neither normalizes nor type-checks.
///
/// The sum/pair forms mirror the kernel: `sum` and `sigma` carry their
/// component expressions, `inl`/`inr`/`fst`/`snd` carry one `value`, `case`
/// carries `sum`/`left`/`right`, and `pair` carries `first`/`second`. Every
/// variant serializes under its `snake_case` `kind` tag like the rest.
// `Serialize`/`Deserialize` are hand-written below. This enum is recursive
// (most variants nest `Box<CertExpr>`); letting serde derive them makes the
// trait solver walk the recursive field bounds and overflow even at a raised
// recursion limit. The manual impl dispatches on the `kind` tag the same way
// the derive would, without generating that recursive generic solve.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CertExpr {
    /// A universe. `Sort 0` is `Prop`.
    Sort { level: u32 },
    /// A bound variable, by de Bruijn index counting binders outward.
    Var { index: u32 },
    /// A constant resolved through the environment.
    Const { name: String },
    /// An exact integer literal, written as `{"kind": "num", "value": <i64>}`.
    /// The field is a signed 64-bit integer: the certificate format has no
    /// floating point and no rounding, and a value outside the `i64` range is
    /// refused by the kernel before a certificate can be written.
    Num { value: i64 },
    /// A calendar-day literal, written as
    /// `{"kind": "date", "value": "2020-05-06"}`. The value is one canonical
    /// `YYYY-MM-DD` string inside `1900-01-01..=9999-12-31`; anything else is
    /// refused when the certificate is parsed (see [`CertDate`]).
    Date { value: CertDate },
    /// A dependent function space.
    Pi {
        binder: Option<String>,
        domain: Box<CertExpr>,
        codomain: Box<CertExpr>,
    },
    /// A lambda abstraction.
    Lam {
        binder: Option<String>,
        domain: Box<CertExpr>,
        body: Box<CertExpr>,
    },
    /// Function application.
    App {
        func: Box<CertExpr>,
        arg: Box<CertExpr>,
    },
    /// A let binding. The kernel zeta-reduces these; they are kept for
    /// faithful round-trip of elaborated terms.
    Let {
        binder: Option<String>,
        value: Box<CertExpr>,
        body: Box<CertExpr>,
    },
    /// `Sum A B` — disjoint union type.
    Sum {
        left: Box<CertExpr>,
        right: Box<CertExpr>,
    },
    /// `Sigma (w : A) B(w)` — dependent pair type.
    Sigma {
        binder: Option<String>,
        domain: Box<CertExpr>,
        body: Box<CertExpr>,
    },
    /// `inl a` — left injection into a sum.
    Inl(Box<CertExpr>),
    /// `inr b` — right injection into a sum.
    Inr(Box<CertExpr>),
    /// `case s of inl x => l x | inr y => r y`; the two branch lambdas are
    /// `left` and `right`.
    Case {
        sum: Box<CertExpr>,
        left: Box<CertExpr>,
        right: Box<CertExpr>,
    },
    /// `(a, b)` — dependent pair of a `Sigma`.
    Pair {
        first: Box<CertExpr>,
        second: Box<CertExpr>,
    },
    /// `fst p` — the first projection of a pair.
    Fst(Box<CertExpr>),
    /// `snd p` — the second projection of a pair.
    Snd(Box<CertExpr>),
}

impl Serialize for CertExpr {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            CertExpr::Sort { level } => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "sort")?;
                map.serialize_field("level", level)?;
                map.end()
            }
            CertExpr::Var { index } => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "var")?;
                map.serialize_field("index", index)?;
                map.end()
            }
            CertExpr::Const { name } => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "const")?;
                map.serialize_field("name", name)?;
                map.end()
            }
            CertExpr::Num { value } => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "num")?;
                map.serialize_field("value", value)?;
                map.end()
            }
            CertExpr::Date { value } => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "date")?;
                map.serialize_field("value", value)?;
                map.end()
            }
            CertExpr::Pi {
                binder,
                domain,
                codomain,
            } => {
                let mut map = serializer.serialize_struct("CertExpr", 4)?;
                map.serialize_field("kind", "pi")?;
                map.serialize_field("binder", binder)?;
                map.serialize_field("domain", domain)?;
                map.serialize_field("codomain", codomain)?;
                map.end()
            }
            CertExpr::Lam {
                binder,
                domain,
                body,
            } => {
                let mut map = serializer.serialize_struct("CertExpr", 4)?;
                map.serialize_field("kind", "lam")?;
                map.serialize_field("binder", binder)?;
                map.serialize_field("domain", domain)?;
                map.serialize_field("body", body)?;
                map.end()
            }
            CertExpr::App { func, arg } => {
                let mut map = serializer.serialize_struct("CertExpr", 3)?;
                map.serialize_field("kind", "app")?;
                map.serialize_field("func", func)?;
                map.serialize_field("arg", arg)?;
                map.end()
            }
            CertExpr::Let {
                binder,
                value,
                body,
            } => {
                let mut map = serializer.serialize_struct("CertExpr", 4)?;
                map.serialize_field("kind", "let")?;
                map.serialize_field("binder", binder)?;
                map.serialize_field("value", value)?;
                map.serialize_field("body", body)?;
                map.end()
            }
            CertExpr::Sum { left, right } => {
                let mut map = serializer.serialize_struct("CertExpr", 3)?;
                map.serialize_field("kind", "sum")?;
                map.serialize_field("left", left)?;
                map.serialize_field("right", right)?;
                map.end()
            }
            CertExpr::Sigma {
                binder,
                domain,
                body,
            } => {
                let mut map = serializer.serialize_struct("CertExpr", 4)?;
                map.serialize_field("kind", "sigma")?;
                map.serialize_field("binder", binder)?;
                map.serialize_field("domain", domain)?;
                map.serialize_field("body", body)?;
                map.end()
            }
            CertExpr::Inl(value) => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "inl")?;
                map.serialize_field("value", value)?;
                map.end()
            }
            CertExpr::Inr(value) => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "inr")?;
                map.serialize_field("value", value)?;
                map.end()
            }
            CertExpr::Case { sum, left, right } => {
                let mut map = serializer.serialize_struct("CertExpr", 4)?;
                map.serialize_field("kind", "case")?;
                map.serialize_field("sum", sum)?;
                map.serialize_field("left", left)?;
                map.serialize_field("right", right)?;
                map.end()
            }
            CertExpr::Pair { first, second } => {
                let mut map = serializer.serialize_struct("CertExpr", 3)?;
                map.serialize_field("kind", "pair")?;
                map.serialize_field("first", first)?;
                map.serialize_field("second", second)?;
                map.end()
            }
            CertExpr::Fst(pair) => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "fst")?;
                map.serialize_field("value", pair)?;
                map.end()
            }
            CertExpr::Snd(pair) => {
                let mut map = serializer.serialize_struct("CertExpr", 2)?;
                map.serialize_field("kind", "snd")?;
                map.serialize_field("value", pair)?;
                map.end()
            }
        }
    }
}

impl<'de> Deserialize<'de> for CertExpr {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        // Parsing through `Value` mirrors `Explicit`: the strict map and field
        // errors stay readable, and the recursive `Box<CertExpr>` fields are
        // parsed by the same `from_value` dispatch instead of a derive-generated
        // recursive generic solve.
        let value = Value::deserialize(deserializer)?;
        CertExpr::from_value(value).map_err(D::Error::custom)
    }
}

/// A JSON expression that cannot be read back into a [`CertExpr`].
#[derive(Debug)]
enum ExprJsonError {
    /// A required field is absent.
    Missing(String),
    /// A field this variant does not carry is present.
    Unknown(String),
    /// The value has the wrong shape or tag.
    Message(String),
}

impl fmt::Display for ExprJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExprJsonError::Missing(field) => write!(f, "missing field `{field}`"),
            ExprJsonError::Unknown(field) => write!(f, "unknown field `{field}`"),
            ExprJsonError::Message(text) => f.write_str(text),
        }
    }
}

impl std::error::Error for ExprJsonError {}

impl CertExpr {
    /// Parse one JSON object into an expression, dispatching on its `kind` tag.
    fn from_value(value: Value) -> Result<CertExpr, ExprJsonError> {
        let mut map = value
            .as_object()
            .cloned()
            .ok_or_else(|| ExprJsonError::Message("expression must be a JSON object".to_owned()))?;
        let kind = match map.remove("kind") {
            Some(Value::String(kind)) => kind,
            Some(_) => {
                return Err(ExprJsonError::Message(
                    "field `kind` must be a string".to_owned(),
                ))
            }
            None => return Err(ExprJsonError::Missing("kind".to_owned())),
        };
        let expr = match kind.as_str() {
            "sort" => CertExpr::Sort {
                level: take_u32(&mut map, "level")?,
            },
            "var" => CertExpr::Var {
                index: take_u32(&mut map, "index")?,
            },
            "const" => CertExpr::Const {
                name: take_string(&mut map, "name")?,
            },
            "num" => CertExpr::Num {
                value: take_i64(&mut map, "value")?,
            },
            "date" => CertExpr::Date {
                value: take_date(&mut map, "value")?,
            },
            "pi" => CertExpr::Pi {
                binder: take_opt_string(&mut map, "binder")?,
                domain: take_expr(&mut map, "domain")?,
                codomain: take_expr(&mut map, "codomain")?,
            },
            "lam" => CertExpr::Lam {
                binder: take_opt_string(&mut map, "binder")?,
                domain: take_expr(&mut map, "domain")?,
                body: take_expr(&mut map, "body")?,
            },
            "app" => CertExpr::App {
                func: take_expr(&mut map, "func")?,
                arg: take_expr(&mut map, "arg")?,
            },
            "let" => CertExpr::Let {
                binder: take_opt_string(&mut map, "binder")?,
                value: take_expr(&mut map, "value")?,
                body: take_expr(&mut map, "body")?,
            },
            "sum" => CertExpr::Sum {
                left: take_expr(&mut map, "left")?,
                right: take_expr(&mut map, "right")?,
            },
            "sigma" => CertExpr::Sigma {
                binder: take_opt_string(&mut map, "binder")?,
                domain: take_expr(&mut map, "domain")?,
                body: take_expr(&mut map, "body")?,
            },
            "inl" => CertExpr::Inl(take_expr(&mut map, "value")?),
            "inr" => CertExpr::Inr(take_expr(&mut map, "value")?),
            "case" => CertExpr::Case {
                sum: take_expr(&mut map, "sum")?,
                left: take_expr(&mut map, "left")?,
                right: take_expr(&mut map, "right")?,
            },
            "pair" => CertExpr::Pair {
                first: take_expr(&mut map, "first")?,
                second: take_expr(&mut map, "second")?,
            },
            "fst" => CertExpr::Fst(take_expr(&mut map, "value")?),
            "snd" => CertExpr::Snd(take_expr(&mut map, "value")?),
            other => return Err(ExprJsonError::Message(format!("unknown variant `{other}`"))),
        };
        if let Some(unknown) = map.keys().next() {
            return Err(ExprJsonError::Unknown(unknown.clone()));
        }
        Ok(expr)
    }
}

type JsonMap = serde_json::Map<String, Value>;

fn take_value(map: &mut JsonMap, key: &str) -> Result<Value, ExprJsonError> {
    map.remove(key)
        .ok_or_else(|| ExprJsonError::Missing(key.to_owned()))
}

fn take_u32(map: &mut JsonMap, key: &str) -> Result<u32, ExprJsonError> {
    match take_value(map, key)? {
        Value::Number(number) => number
            .as_u64()
            .and_then(|number| u32::try_from(number).ok())
            .ok_or_else(|| ExprJsonError::Message(format!("field `{key}` must be a u32 integer"))),
        _ => Err(ExprJsonError::Message(format!(
            "field `{key}` must be a u32 integer"
        ))),
    }
}

fn take_i64(map: &mut JsonMap, key: &str) -> Result<i64, ExprJsonError> {
    match take_value(map, key)? {
        Value::Number(number) => number
            .as_i64()
            .ok_or_else(|| ExprJsonError::Message(format!("field `{key}` must be an i64 integer"))),
        _ => Err(ExprJsonError::Message(format!(
            "field `{key}` must be an i64 integer"
        ))),
    }
}

fn take_string(map: &mut JsonMap, key: &str) -> Result<String, ExprJsonError> {
    match take_value(map, key)? {
        Value::String(text) => Ok(text),
        _ => Err(ExprJsonError::Message(format!(
            "field `{key}` must be a string"
        ))),
    }
}

fn take_opt_string(map: &mut JsonMap, key: &str) -> Result<Option<String>, ExprJsonError> {
    match take_value(map, key)? {
        Value::Null => Ok(None),
        Value::String(text) => Ok(Some(text)),
        _ => Err(ExprJsonError::Message(format!(
            "field `{key}` must be a string or null"
        ))),
    }
}

fn take_expr(map: &mut JsonMap, key: &str) -> Result<Box<CertExpr>, ExprJsonError> {
    CertExpr::from_value(take_value(map, key)?).map(Box::new)
}

fn take_date(map: &mut JsonMap, key: &str) -> Result<CertDate, ExprJsonError> {
    match take_value(map, key)? {
        Value::String(text) => CertDate::parse(&text).map_err(ExprJsonError::Message),
        _ => Err(ExprJsonError::Message(format!(
            "field `{key}` must be a string"
        ))),
    }
}

/// A kernel expression cannot be written into the certificate IR: only a
/// de Bruijn index that overflows the certificate's 32-bit index field can
/// fail the conversion; every expression form has an IR variant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprEncodeError {
    /// The de Bruijn index that does not fit in the certificate's `u32` field.
    pub index: usize,
}

impl fmt::Display for ExprEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "de Bruijn index {} does not fit in the certificate's 32-bit index field",
            self.index
        )
    }
}

impl std::error::Error for ExprEncodeError {}

impl TryFrom<&Expr> for CertExpr {
    type Error = ExprEncodeError;

    fn try_from(expr: &Expr) -> Result<Self, Self::Error> {
        Ok(match expr {
            Expr::Sort(level) => CertExpr::Sort { level: *level },
            Expr::Var(index) => CertExpr::Var {
                index: u32::try_from(*index).map_err(|_| ExprEncodeError { index: *index })?,
            },
            Expr::Const(name) => CertExpr::Const {
                name: name.to_string(),
            },
            Expr::Num(value) => CertExpr::Num { value: *value },
            Expr::Date(value) => CertExpr::Date {
                value: CertDate::new(*value),
            },
            Expr::Pi {
                name,
                domain,
                codomain,
            } => CertExpr::Pi {
                binder: name.as_deref().map(str::to_owned),
                domain: Box::new(CertExpr::try_from(domain.as_ref())?),
                codomain: Box::new(CertExpr::try_from(codomain.as_ref())?),
            },
            Expr::Lam { name, domain, body } => CertExpr::Lam {
                binder: name.as_deref().map(str::to_owned),
                domain: Box::new(CertExpr::try_from(domain.as_ref())?),
                body: Box::new(CertExpr::try_from(body.as_ref())?),
            },
            Expr::App { func, arg } => CertExpr::App {
                func: Box::new(CertExpr::try_from(func.as_ref())?),
                arg: Box::new(CertExpr::try_from(arg.as_ref())?),
            },
            Expr::Let { name, value, body } => CertExpr::Let {
                binder: name.as_deref().map(str::to_owned),
                value: Box::new(CertExpr::try_from(value.as_ref())?),
                body: Box::new(CertExpr::try_from(body.as_ref())?),
            },
            Expr::Sum { left, right } => CertExpr::Sum {
                left: Box::new(CertExpr::try_from(left.as_ref())?),
                right: Box::new(CertExpr::try_from(right.as_ref())?),
            },
            Expr::Sigma { name, domain, body } => CertExpr::Sigma {
                binder: name.as_deref().map(str::to_owned),
                domain: Box::new(CertExpr::try_from(domain.as_ref())?),
                body: Box::new(CertExpr::try_from(body.as_ref())?),
            },
            Expr::Inl(value) => CertExpr::Inl(Box::new(CertExpr::try_from(value.as_ref())?)),
            Expr::Inr(value) => CertExpr::Inr(Box::new(CertExpr::try_from(value.as_ref())?)),
            Expr::Case { sum, left, right } => CertExpr::Case {
                sum: Box::new(CertExpr::try_from(sum.as_ref())?),
                left: Box::new(CertExpr::try_from(left.as_ref())?),
                right: Box::new(CertExpr::try_from(right.as_ref())?),
            },
            Expr::Pair(first, second) => CertExpr::Pair {
                first: Box::new(CertExpr::try_from(first.as_ref())?),
                second: Box::new(CertExpr::try_from(second.as_ref())?),
            },
            Expr::Fst(pair) => CertExpr::Fst(Box::new(CertExpr::try_from(pair.as_ref())?)),
            Expr::Snd(pair) => CertExpr::Snd(Box::new(CertExpr::try_from(pair.as_ref())?)),
        })
    }
}

impl TryFrom<Expr> for CertExpr {
    type Error = ExprEncodeError;

    fn try_from(expr: Expr) -> Result<Self, Self::Error> {
        CertExpr::try_from(&expr)
    }
}

impl From<&CertExpr> for Expr {
    fn from(expr: &CertExpr) -> Self {
        match expr {
            CertExpr::Sort { level } => Expr::Sort(*level),
            CertExpr::Var { index } => Expr::Var(*index as usize),
            CertExpr::Const { name } => Expr::constant(name),
            CertExpr::Num { value } => Expr::Num(*value),
            CertExpr::Date { value } => Expr::Date(value.date()),
            CertExpr::Pi {
                binder,
                domain,
                codomain,
            } => Expr::Pi {
                name: binder.as_deref().map(std_deduce_kernel::name),
                domain: Box::new(Expr::from(domain.as_ref())),
                codomain: Box::new(Expr::from(codomain.as_ref())),
            },
            CertExpr::Lam {
                binder,
                domain,
                body,
            } => Expr::Lam {
                name: binder.as_deref().map(std_deduce_kernel::name),
                domain: Box::new(Expr::from(domain.as_ref())),
                body: Box::new(Expr::from(body.as_ref())),
            },
            CertExpr::App { func, arg } => Expr::App {
                func: Box::new(Expr::from(func.as_ref())),
                arg: Box::new(Expr::from(arg.as_ref())),
            },
            CertExpr::Let {
                binder,
                value,
                body,
            } => Expr::Let {
                name: binder.as_deref().map(std_deduce_kernel::name),
                value: Box::new(Expr::from(value.as_ref())),
                body: Box::new(Expr::from(body.as_ref())),
            },
            CertExpr::Sum { left, right } => Expr::Sum {
                left: Box::new(Expr::from(left.as_ref())),
                right: Box::new(Expr::from(right.as_ref())),
            },
            CertExpr::Sigma {
                binder,
                domain,
                body,
            } => Expr::Sigma {
                name: binder.as_deref().map(std_deduce_kernel::name),
                domain: Box::new(Expr::from(domain.as_ref())),
                body: Box::new(Expr::from(body.as_ref())),
            },
            CertExpr::Inl(value) => Expr::Inl(Box::new(Expr::from(value.as_ref()))),
            CertExpr::Inr(value) => Expr::Inr(Box::new(Expr::from(value.as_ref()))),
            CertExpr::Case { sum, left, right } => Expr::Case {
                sum: Box::new(Expr::from(sum.as_ref())),
                left: Box::new(Expr::from(left.as_ref())),
                right: Box::new(Expr::from(right.as_ref())),
            },
            CertExpr::Pair { first, second } => Expr::Pair(
                Box::new(Expr::from(first.as_ref())),
                Box::new(Expr::from(second.as_ref())),
            ),
            CertExpr::Fst(pair) => Expr::Fst(Box::new(Expr::from(pair.as_ref()))),
            CertExpr::Snd(pair) => Expr::Snd(Box::new(Expr::from(pair.as_ref()))),
        }
    }
}

impl From<CertExpr> for Expr {
    fn from(expr: CertExpr) -> Self {
        Expr::from(&expr)
    }
}
