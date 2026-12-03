//! Restricted Lean type syntax and its smaller executable value fragment.
//!
//! Registry checks are syntactic checks, not Lean elaboration or kernel validation.
//! Unknown qualified names can be parsed, but `validate` rejects unregistered names.

use anyhow::{Result, bail, ensure};
use num_bigint::BigUint;
use serde::de::{DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;
use std::str::FromStr;

/// Resource limits include parentheses in parser depth and every AST node in nodes.
/// The defaults also apply to AST deserialization and value-type conversion.
/// Parsing bounds total source bytes. Serde bounds cumulative identifier/index
/// bytes after each string is decoded; callers must bound raw transport bytes
/// separately (including whitespace and field names).
#[derive(Debug, Clone, Copy)]
pub struct TypeLimits {
    pub max_depth: usize,
    pub max_nodes: usize,
    pub max_bytes: usize,
}

impl Default for TypeLimits {
    fn default() -> Self {
        Self {
            max_depth: 64,
            max_nodes: 4096,
            max_bytes: 65536,
        }
    }
}

/// Numeric indices are syntax nodes, not executable types. In the registered
/// fragment a numeric index is accepted only as the bound of `Fin`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LeanType {
    Name {
        name: String,
    },
    Numeric {
        #[serde(serialize_with = "serialize_biguint")]
        value: BigUint,
    },
    Application {
        function: Box<Self>,
        arguments: Vec<Self>,
    },
    Product {
        left: Box<Self>,
        right: Box<Self>,
    },
    Arrow {
        left: Box<Self>,
        right: Box<Self>,
    },
}

// A seed shares one budget through recursive map values, so tagged JSON cannot
// allocate an unbounded AST before the depth/node checks are applied.
struct LeanTypeSeed {
    budget: Rc<RefCell<Budget>>,
    depth: usize,
}

impl<'de> DeserializeSeed<'de> for LeanTypeSeed {
    type Value = LeanType;
    fn deserialize<D: Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<Self::Value, D::Error> {
        self.budget
            .borrow_mut()
            .node(self.depth)
            .map_err(serde::de::Error::custom)?;
        deserializer.deserialize_struct(
            "LeanType",
            &[
                "kind",
                "name",
                "value",
                "function",
                "arguments",
                "left",
                "right",
            ],
            LeanTypeVisitor {
                budget: self.budget,
                depth: self.depth,
            },
        )
    }
}

struct LeanTypeVisitor {
    budget: Rc<RefCell<Budget>>,
    depth: usize,
}
impl<'de> Visitor<'de> for LeanTypeVisitor {
    type Value = LeanType;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a tagged LeanType object")
    }
    fn visit_map<M: MapAccess<'de>>(
        self,
        mut map: M,
    ) -> std::result::Result<Self::Value, M::Error> {
        let (mut kind, mut name, mut numeric, mut function, mut arguments, mut left, mut right) =
            (None, None, None, None, None, None, None);
        while let Some(key) = map.next_key::<String>()? {
            match key.as_str() {
                "kind" => set_once(&mut kind, map.next_value::<String>()?, "kind")?,
                "name" => set_once(&mut name, map.next_value::<String>()?, "name")?,
                "value" => {
                    let raw = map.next_value::<String>()?;
                    self.budget
                        .borrow_mut()
                        .bytes(raw.len())
                        .map_err(serde::de::Error::custom)?;
                    if raw.is_empty() || !raw.bytes().all(|c| c.is_ascii_digit()) {
                        return Err(serde::de::Error::custom(
                            "numeric index requires decimal digits",
                        ));
                    }
                    let value = BigUint::from_str(&raw).map_err(serde::de::Error::custom)?;
                    set_once(&mut numeric, value, "value")?;
                }
                "function" => set_once(
                    &mut function,
                    map.next_value_seed(LeanTypeSeed {
                        budget: self.budget.clone(),
                        depth: self.depth + 1,
                    })?,
                    "function",
                )?,
                "arguments" => set_once(
                    &mut arguments,
                    map.next_value_seed(LeanTypeVecSeed {
                        budget: self.budget.clone(),
                        depth: self.depth + 1,
                    })?,
                    "arguments",
                )?,
                "left" => set_once(
                    &mut left,
                    map.next_value_seed(LeanTypeSeed {
                        budget: self.budget.clone(),
                        depth: self.depth + 1,
                    })?,
                    "left",
                )?,
                "right" => set_once(
                    &mut right,
                    map.next_value_seed(LeanTypeSeed {
                        budget: self.budget.clone(),
                        depth: self.depth + 1,
                    })?,
                    "right",
                )?,
                _ => {
                    return Err(serde::de::Error::custom(format!(
                        "unexpected LeanType field {key}"
                    )));
                }
            }
        }
        let kind = kind.ok_or_else(|| serde::de::Error::missing_field("kind"))?;
        let no_children = numeric.is_none()
            && function.is_none()
            && arguments.is_none()
            && left.is_none()
            && right.is_none();
        let result = match kind.as_str() {
            "name" => {
                let name = name.ok_or_else(|| serde::de::Error::missing_field("name"))?;
                if !no_children || !valid_name(&name) {
                    return Err(serde::de::Error::custom("invalid name LeanType shape"));
                }
                self.budget
                    .borrow_mut()
                    .bytes(name.len())
                    .map_err(serde::de::Error::custom)?;
                LeanType::Name {
                    name: canonical_name(&name).to_owned(),
                }
            }
            "numeric" => {
                let value = numeric.ok_or_else(|| serde::de::Error::missing_field("value"))?;
                if name.is_some()
                    || function.is_some()
                    || arguments.is_some()
                    || left.is_some()
                    || right.is_some()
                {
                    return Err(serde::de::Error::custom("invalid numeric LeanType shape"));
                }
                LeanType::Numeric { value }
            }
            "application" => {
                if name.is_some() || numeric.is_some() || left.is_some() || right.is_some() {
                    return Err(serde::de::Error::custom(
                        "invalid application LeanType shape",
                    ));
                }
                let function =
                    function.ok_or_else(|| serde::de::Error::missing_field("function"))?;
                let arguments =
                    arguments.ok_or_else(|| serde::de::Error::missing_field("arguments"))?;
                if arguments.is_empty() {
                    return Err(serde::de::Error::custom("application requires arguments"));
                }
                LeanType::Application {
                    function: Box::new(function),
                    arguments,
                }
            }
            "product" | "arrow" => {
                if name.is_some() || numeric.is_some() || function.is_some() || arguments.is_some()
                {
                    return Err(serde::de::Error::custom("invalid binary LeanType shape"));
                }
                let left = Box::new(left.ok_or_else(|| serde::de::Error::missing_field("left"))?);
                let right =
                    Box::new(right.ok_or_else(|| serde::de::Error::missing_field("right"))?);
                if kind == "product" {
                    LeanType::Product { left, right }
                } else {
                    LeanType::Arrow { left, right }
                }
            }
            _ => {
                return Err(serde::de::Error::custom(format!(
                    "unknown LeanType kind: {kind}"
                )));
            }
        };
        Ok(result)
    }
}

fn set_once<E: serde::de::Error, T>(
    slot: &mut Option<T>,
    value: T,
    field: &str,
) -> std::result::Result<(), E> {
    if slot.replace(value).is_some() {
        return Err(E::custom(format!("duplicate LeanType field {field}")));
    }
    Ok(())
}

struct LeanTypeVecSeed {
    budget: Rc<RefCell<Budget>>,
    depth: usize,
}
impl<'de> DeserializeSeed<'de> for LeanTypeVecSeed {
    type Value = Vec<LeanType>;
    fn deserialize<D: Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<Self::Value, D::Error> {
        deserializer.deserialize_seq(LeanTypeVecVisitor {
            budget: self.budget,
            depth: self.depth,
        })
    }
}
struct LeanTypeVecVisitor {
    budget: Rc<RefCell<Budget>>,
    depth: usize,
}
impl<'de> Visitor<'de> for LeanTypeVecVisitor {
    type Value = Vec<LeanType>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a bounded list of LeanType arguments")
    }
    fn visit_seq<S: SeqAccess<'de>>(
        self,
        mut seq: S,
    ) -> std::result::Result<Self::Value, S::Error> {
        let mut values = Vec::new();
        while let Some(value) = seq.next_element_seed(LeanTypeSeed {
            budget: self.budget.clone(),
            depth: self.depth,
        })? {
            values.push(value);
        }
        Ok(values)
    }
}

impl<'de> Deserialize<'de> for LeanType {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        LeanTypeSeed {
            budget: Rc::new(RefCell::new(Budget::new(TypeLimits::default()))),
            depth: 1,
        }
        .deserialize(deserializer)
    }
}

fn serialize_biguint<S: serde::Serializer>(
    value: &BigUint,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.serialize_str(&value.to_string())
}

impl LeanType {
    /// Parse syntax; call `validate` for registry membership and arity checking.
    pub fn parse(text: &str) -> Result<Self> {
        Self::parse_with_limits(text, TypeLimits::default())
    }

    pub fn parse_with_limits(text: &str, limits: TypeLimits) -> Result<Self> {
        ensure!(
            text.len() <= limits.max_bytes,
            "Lean type byte limit exceeded"
        );
        let mut parser = Parser {
            text,
            cursor: 0,
            budget: Budget::new(limits),
        };
        let result = parser.arrow(1)?;
        parser.space();
        ensure!(
            parser.cursor == text.len(),
            "unexpected type syntax at byte {}",
            parser.cursor
        );
        result.check_limits(limits)?;
        Ok(result)
    }

    pub fn to_lean(&self) -> String {
        self.render(0, false)
    }

    fn precedence(&self) -> u8 {
        match self {
            Self::Arrow { .. } => 1,
            Self::Product { .. } => 2,
            Self::Application { .. } => 3,
            _ => 4,
        }
    }

    fn render(&self, parent: u8, equal_parens: bool) -> String {
        let prec = self.precedence();
        let text = match self {
            Self::Name { name } => canonical_name(name).to_owned(),
            Self::Numeric { value } => value.to_string(),
            Self::Application {
                function,
                arguments,
            } => {
                let mut text = function.render(prec, true);
                for arg in arguments {
                    text.push(' ');
                    text.push_str(&arg.render(prec, true));
                }
                text
            }
            Self::Product { left, right } | Self::Arrow { left, right } => {
                let op = if matches!(self, Self::Product { .. }) {
                    " × "
                } else {
                    " → "
                };
                format!(
                    "{}{op}{}",
                    left.render(prec, true),
                    right.render(prec, false)
                )
            }
        };
        if prec < parent || (prec == parent && equal_parens) {
            format!("({text})")
        } else {
            text
        }
    }

    pub fn check_limits(&self, limits: TypeLimits) -> Result<()> {
        let mut budget = Budget::new(limits);
        self.check(1, &mut budget)
    }

    fn check(&self, depth: usize, budget: &mut Budget) -> Result<()> {
        budget.node(depth)?;
        match self {
            Self::Name { name } => {
                ensure!(valid_name(name), "invalid qualified Lean name: {name}");
                budget.bytes(name.len())?;
            }
            Self::Numeric { value } => budget.bytes(value.to_string().len())?,
            Self::Application {
                function,
                arguments,
            } => {
                ensure!(!arguments.is_empty(), "application requires arguments");
                function.check(depth + 1, budget)?;
                for arg in arguments {
                    arg.check(depth + 1, budget)?;
                }
            }
            Self::Product { left, right } | Self::Arrow { left, right } => {
                left.check(depth + 1, budget)?;
                right.check(depth + 1, budget)?;
            }
        }
        Ok(())
    }

    /// Registered type-level syntax, which is broader than value codec support.
    pub fn validate(&self) -> Result<()> {
        self.check_limits(TypeLimits::default())?;
        validate_registered(self, false)
    }
}

fn canonical_name(name: &str) -> &str {
    match name {
        "ℕ" => "Nat",
        "ℤ" => "Int",
        "ℚ" => "Rat",
        _ => name,
    }
}

fn valid_name(name: &str) -> bool {
    if matches!(name, "ℕ" | "ℤ" | "ℚ") {
        return true;
    }
    name.split('.').all(|part| {
        let mut chars = part.chars();
        matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
    })
}

// Mirrors lean_type_registry.json; HashMap is the legacy codec's explicit alias.
fn arity(name: &str) -> Result<Option<usize>> {
    Ok(match canonical_name(name) {
        "Nat" | "Int" | "Rat" | "Float" | "Bool" | "Char" | "String" | "Unit" | "UInt8"
        | "Prop" => Some(0),
        "List" | "Array" | "Option" | "Set" | "Subtype" | "Fin" => Some(1),
        "Prod" | "Map" | "Std.HashMap" | "HashMap" => Some(2),
        "Type" => None,
        _ => bail!("unregistered Lean type name: {name}"),
    })
}

fn application_parts(t: &LeanType) -> (&LeanType, Vec<&LeanType>) {
    match t {
        LeanType::Application {
            function,
            arguments,
        } => {
            let (head, mut args) = application_parts(function);
            args.extend(arguments);
            (head, args)
        }
        _ => (t, vec![]),
    }
}

fn validate_registered(t: &LeanType, numeric_index: bool) -> Result<()> {
    match t {
        LeanType::Numeric { .. } => ensure!(
            numeric_index,
            "numeric index is only supported as a Fin bound"
        ),
        LeanType::Name { name } => ensure!(
            arity(name)?.is_none_or(|n| n == 0),
            "{name} expects type arguments, got 0"
        ),
        LeanType::Application { .. } => {
            let (head, args) = application_parts(t);
            let LeanType::Name { name } = head else {
                bail!("registered application requires a named constructor")
            };
            if let Some(expected) = arity(name)? {
                ensure!(
                    args.len() == expected,
                    "{name} expects {expected} arguments, got {}",
                    args.len()
                );
            }
            for arg in args {
                validate_registered(arg, name == "Fin")?;
            }
        }
        LeanType::Product { left, right } | LeanType::Arrow { left, right } => {
            validate_registered(left, false)?;
            validate_registered(right, false)?;
        }
    }
    Ok(())
}

/// Executable value types. Type-level Map/Set/Subtype/Prop/Type and arrows have
/// no general value codec. `Fin 0` is a valid type with no inhabitants.
/// Serde uses the LeanType tagged wire schema and its bounded deserializer, then
/// validates conversion, so serialized data cannot bypass executable-type checks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "LeanType", into = "LeanType")]
pub enum ValueType {
    Nat,
    Int,
    Rat,
    Float,
    Bool,
    Char,
    String,
    Unit,
    UInt8,
    List(Box<Self>),
    Array(Box<Self>),
    Option(Box<Self>),
    Product(Box<Self>, Box<Self>),
    HashMap(Box<Self>, Box<Self>),
    Fin(BigUint),
}

impl ValueType {
    /// Bound a manually built value type before cloning or recursive rendering.
    pub fn check_limits(&self, limits: TypeLimits) -> Result<()> {
        let mut stack = vec![(self, 1_usize)];
        let mut nodes = 0_usize;
        let mut bytes = 0_u64;
        while let Some((t, depth)) = stack.pop() {
            ensure!(depth <= limits.max_depth, "value type depth limit exceeded");
            nodes += 1;
            ensure!(nodes <= limits.max_nodes, "value type node limit exceeded");
            let width = match t {
                Self::List(t) | Self::Array(t) | Self::Option(t) => {
                    stack.push((t, depth + 1));
                    8
                }
                Self::Product(a, b) | Self::HashMap(a, b) => {
                    stack.push((a, depth + 1));
                    stack.push((b, depth + 1));
                    16
                }
                Self::Fin(n) => n.bits().saturating_add(2) / 3 + 8,
                _ => 8,
            };
            bytes = bytes.saturating_add(width);
            ensure!(
                bytes <= limits.max_bytes as u64,
                "value type byte limit exceeded"
            );
        }
        Ok(())
    }

    /// Additional restrictions required for a concrete value codec.
    pub fn validate_codec(&self) -> Result<()> {
        self.check_limits(TypeLimits::default())?;
        fn key(t: &ValueType) -> bool {
            match t {
                ValueType::Float
                | ValueType::List(_)
                | ValueType::Array(_)
                | ValueType::HashMap(..) => false,
                ValueType::Option(t) => key(t),
                ValueType::Product(a, b) => key(a) && key(b),
                _ => true,
            }
        }
        fn check(t: &ValueType) -> Result<()> {
            match t {
                ValueType::HashMap(k, v) => {
                    ensure!(key(k), "unsupported HashMap key type: {}", k.to_lean());
                    check(v)?;
                }
                ValueType::List(t) | ValueType::Array(t) | ValueType::Option(t) => check(t)?,
                ValueType::Product(a, b) => {
                    check(a)?;
                    check(b)?;
                }
                _ => (),
            }
            Ok(())
        }
        check(self)
    }

    pub fn parse(text: &str) -> Result<Self> {
        Self::try_from(&LeanType::parse(text)?)
    }
    pub fn to_lean(&self) -> String {
        self.to_ast().to_lean()
    }
    pub fn to_ast(&self) -> LeanType {
        let name = |s: &str| LeanType::Name { name: s.into() };
        let app = |s: &str, arguments| LeanType::Application {
            function: Box::new(name(s)),
            arguments,
        };
        match self {
            Self::Nat => name("Nat"),
            Self::Int => name("Int"),
            Self::Rat => name("Rat"),
            Self::Float => name("Float"),
            Self::Bool => name("Bool"),
            Self::Char => name("Char"),
            Self::String => name("String"),
            Self::Unit => name("Unit"),
            Self::UInt8 => name("UInt8"),
            Self::List(t) => app("List", vec![t.to_ast()]),
            Self::Array(t) => app("Array", vec![t.to_ast()]),
            Self::Option(t) => app("Option", vec![t.to_ast()]),
            Self::Product(a, b) => LeanType::Product {
                left: Box::new(a.to_ast()),
                right: Box::new(b.to_ast()),
            },
            Self::HashMap(a, b) => app("Std.HashMap", vec![a.to_ast(), b.to_ast()]),
            Self::Fin(bound) => app(
                "Fin",
                vec![LeanType::Numeric {
                    value: bound.clone(),
                }],
            ),
        }
    }
    fn convert(t: &LeanType) -> Result<Self> {
        match t {
            LeanType::Name { name } => Ok(match canonical_name(name) {
                "Nat" => Self::Nat,
                "Int" => Self::Int,
                "Rat" => Self::Rat,
                "Float" => Self::Float,
                "Bool" => Self::Bool,
                "Char" => Self::Char,
                "String" => Self::String,
                "Unit" => Self::Unit,
                "UInt8" => Self::UInt8,
                _ => bail!("no value codec for type {name}"),
            }),
            LeanType::Product { left, right } => Ok(Self::Product(
                Box::new(Self::convert(left)?),
                Box::new(Self::convert(right)?),
            )),
            LeanType::Application { .. } => {
                let (head, args) = application_parts(t);
                let LeanType::Name { name } = head else {
                    bail!("no value codec for unnamed application")
                };
                let child = |i: usize| Self::convert(args[i]).map(Box::new);
                Ok(match name.as_str() {
                    "List" => Self::List(child(0)?),
                    "Array" => Self::Array(child(0)?),
                    "Option" => Self::Option(child(0)?),
                    "Prod" => Self::Product(child(0)?, child(1)?),
                    "Std.HashMap" | "HashMap" => Self::HashMap(child(0)?, child(1)?),
                    "Fin" => {
                        let LeanType::Numeric { value } = args[0] else {
                            bail!("Fin value codec requires a literal natural bound")
                        };
                        Self::Fin(value.clone())
                    }
                    _ => bail!("no value codec for type constructor {name}"),
                })
            }
            LeanType::Arrow { .. } => bail!("no value codec for function types"),
            LeanType::Numeric { .. } => bail!("numeric index is not a value type"),
        }
    }
}

impl From<ValueType> for LeanType {
    fn from(t: ValueType) -> Self {
        t.to_ast()
    }
}
impl TryFrom<&LeanType> for ValueType {
    type Error = anyhow::Error;
    fn try_from(t: &LeanType) -> Result<Self> {
        t.validate()?;
        Self::convert(t)
    }
}
impl TryFrom<LeanType> for ValueType {
    type Error = anyhow::Error;
    fn try_from(t: LeanType) -> Result<Self> {
        Self::try_from(&t)
    }
}
impl fmt::Display for LeanType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_lean())
    }
}
impl fmt::Display for ValueType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_lean())
    }
}

struct Budget {
    limits: TypeLimits,
    nodes: usize,
    bytes: usize,
}
impl Budget {
    fn new(limits: TypeLimits) -> Self {
        Self {
            limits,
            nodes: 0,
            bytes: 0,
        }
    }
    fn node(&mut self, depth: usize) -> Result<()> {
        ensure!(
            depth <= self.limits.max_depth,
            "Lean type depth limit exceeded"
        );
        ensure!(
            self.nodes < self.limits.max_nodes,
            "Lean type node limit exceeded"
        );
        self.nodes += 1;
        Ok(())
    }
    fn bytes(&mut self, count: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_add(count)
            .ok_or_else(|| anyhow::anyhow!("Lean type byte limit exceeded"))?;
        ensure!(
            self.bytes <= self.limits.max_bytes,
            "Lean type byte limit exceeded"
        );
        Ok(())
    }
}

struct Parser<'a> {
    text: &'a str,
    cursor: usize,
    budget: Budget,
}
impl Parser<'_> {
    fn space(&mut self) {
        while let Some(c) = self.text[self.cursor..].chars().next() {
            if !c.is_whitespace() {
                break;
            }
            self.cursor += c.len_utf8();
        }
    }
    fn accept(&mut self, s: &str) -> bool {
        self.space();
        if self.text[self.cursor..].starts_with(s) {
            self.cursor += s.len();
            true
        } else {
            false
        }
    }
    fn depth(&self, depth: usize) -> Result<()> {
        ensure!(
            depth <= self.budget.limits.max_depth,
            "Lean type depth limit exceeded"
        );
        Ok(())
    }
    fn arrow(&mut self, depth: usize) -> Result<LeanType> {
        self.depth(depth)?;
        let left = self.product(depth)?;
        if self.accept("->") || self.accept("→") {
            self.budget.node(depth)?;
            Ok(LeanType::Arrow {
                left: Box::new(left),
                right: Box::new(self.arrow(depth + 1)?),
            })
        } else {
            Ok(left)
        }
    }
    fn product(&mut self, depth: usize) -> Result<LeanType> {
        self.depth(depth)?;
        let left = self.application(depth)?;
        if self.accept("×") {
            self.budget.node(depth)?;
            Ok(LeanType::Product {
                left: Box::new(left),
                right: Box::new(self.product(depth + 1)?),
            })
        } else {
            Ok(left)
        }
    }
    fn application(&mut self, depth: usize) -> Result<LeanType> {
        let function = self.atom(depth)?;
        let mut arguments = vec![];
        loop {
            self.space();
            let next = self.text[self.cursor..].chars().next();
            if !matches!(next, Some(c) if c == '(' || c.is_ascii_alphanumeric() || c == '_' || matches!(c, 'ℕ' | 'ℤ' | 'ℚ'))
            {
                break;
            }
            arguments.push(self.atom(depth + 1)?);
        }
        if arguments.is_empty() {
            Ok(function)
        } else {
            self.budget.node(depth)?;
            Ok(LeanType::Application {
                function: Box::new(function),
                arguments,
            })
        }
    }
    fn atom(&mut self, depth: usize) -> Result<LeanType> {
        self.depth(depth)?;
        if self.accept("(") {
            let t = self.arrow(depth + 1)?;
            ensure!(
                self.accept(")"),
                "missing closing parenthesis at byte {}",
                self.cursor
            );
            return Ok(t);
        }
        self.space();
        self.budget.node(depth)?;
        let start = self.cursor;
        let numeric = self.text[self.cursor..].starts_with(|c: char| c.is_ascii_digit());
        while let Some(c) = self.text[self.cursor..].chars().next() {
            let allowed = if numeric {
                c.is_ascii_digit()
            } else {
                c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '.' | 'ℕ' | 'ℤ' | 'ℚ')
            };
            if !allowed {
                break;
            }
            self.cursor += c.len_utf8();
        }
        let token = &self.text[start..self.cursor];
        ensure!(!token.is_empty(), "expected type atom at byte {start}");
        if numeric {
            ensure!(
                !self.text[self.cursor..].starts_with(|c: char| c.is_ascii_alphabetic()
                    || c == '_'
                    || c == '.'
                    || matches!(c, '\'' | 'ℕ' | 'ℤ' | 'ℚ')),
                "missing separator after numeric index"
            );
            Ok(LeanType::Numeric {
                value: token.parse()?,
            })
        } else {
            ensure!(valid_name(token), "invalid qualified Lean name: {token}");
            Ok(LeanType::Name {
                name: canonical_name(token).into(),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precedence_associativity_unicode_and_qualified_round_trips() {
        for (input, expected) in [
            ("ℕ -> ℤ × ℚ", "Nat → Int × Rat"),
            ("List (Option Nat)", "List (Option Nat)"),
            ("(Nat -> Int) -> Bool", "(Nat → Int) → Bool"),
            ("Nat -> Int -> Bool", "Nat → Int → Bool"),
            ("(Nat × Int) × Bool", "(Nat × Int) × Bool"),
            ("Nat × Int × Bool", "Nat × Int × Bool"),
            ("(Prod Nat) Int", "(Prod Nat) Int"),
            ("A.B.foo' (List Nat)", "A.B.foo' (List Nat)"),
            ("Fin 000123", "Fin 123"),
        ] {
            let ast = LeanType::parse(input).unwrap();
            assert_eq!(ast.to_lean(), expected);
            assert_eq!(LeanType::parse(expected).unwrap(), ast);
            let json = serde_json::to_string(&ast).unwrap();
            assert_eq!(serde_json::from_str::<LeanType>(&json).unwrap(), ast);
        }
    }

    #[test]
    fn registry_matches_python_and_checks_every_argument() {
        let registry: serde_json::Value = serde_json::from_str(include_str!(
            "../../../specbridge/e2e/base/lean_type_registry.json"
        ))
        .unwrap();
        for (name, spec) in registry["types"].as_object().unwrap() {
            assert_eq!(
                arity(name).unwrap(),
                spec["arity"].as_u64().map(|n| n as usize)
            );
            let expression = match spec["arity"].as_u64() {
                Some(1) if name == "Fin" => "Fin 10".to_owned(),
                Some(1) => format!("{name} Nat"),
                Some(2) => format!("{name} Nat Int"),
                _ => name.to_owned(),
            };
            LeanType::parse(&expression).unwrap().validate().unwrap();
        }
        for bad in [
            "Unknown.Name",
            "List",
            "Option Nat Int",
            "Nat Int",
            "Prod Nat",
            "List (Option)",
            "Map Nat Unknown",
            "List 3",
            "3",
            "Fin 3 4",
            "Fin (List 3)",
        ] {
            assert!(LeanType::parse(bad).unwrap().validate().is_err(), "{bad}");
        }
        LeanType::parse("(Prod Nat) Int")
            .unwrap()
            .validate()
            .unwrap();
    }

    #[test]
    fn complete_value_fragment_and_explicit_unsupported_types() {
        for text in [
            "Nat",
            "Int",
            "Rat",
            "Float",
            "Bool",
            "Char",
            "String",
            "Unit",
            "UInt8",
            "List Nat",
            "Array Int",
            "Option (List Char)",
            "Prod Nat Int",
            "Nat × Int",
            "HashMap String (List Nat)",
            "Std.HashMap Nat Bool",
            "Fin 0",
            "Fin 9999999999999999999999999999999999999999999999999999999999999999999",
        ] {
            let value = ValueType::parse(text).unwrap();
            assert_eq!(ValueType::parse(&value.to_lean()).unwrap(), value);
            let json = serde_json::to_string(&value).unwrap();
            assert_eq!(serde_json::from_str::<ValueType>(&json).unwrap(), value);
        }
        assert_eq!(ValueType::parse("ℕ").unwrap(), ValueType::Nat);
        assert_eq!(
            ValueType::parse("HashMap Nat Int").unwrap().to_lean(),
            "Std.HashMap Nat Int"
        );
        for text in [
            "Map Nat Int",
            "Set Nat",
            "Subtype Nat",
            "Prop",
            "Type",
            "Nat -> Int",
            "List Prop",
            "Fin Nat",
        ] {
            let ast = LeanType::parse(text).unwrap();
            ast.validate().unwrap();
            assert!(ValueType::try_from(&ast).is_err(), "{text}");
            assert!(
                serde_json::from_str::<ValueType>(&serde_json::to_string(&ast).unwrap()).is_err()
            );
        }
    }

    #[test]
    fn malformed_syntax_and_wire_shapes_fail() {
        for bad in [
            "",
            " ",
            "()",
            "Nat)",
            "(Nat",
            "Nat ->",
            "Nat ×",
            "Foo..Bar",
            "Foo.",
            ".Foo",
            "Fin -1",
            "Fin 1Nat",
            "Fin 1.0",
            "Nat; Int",
            "List {Nat}",
            "ℕfoo",
        ] {
            assert!(LeanType::parse(bad).is_err(), "{bad}");
        }
        for json in [
            r#"{"kind":"name","name":"Nat","left":{"kind":"name","name":"Int"}}"#,
            r#"{"kind":"name","name":"Nat","name":"Int"}"#,
            r#"{"kind":"name","name":"A..B"}"#,
            r#"{"kind":"numeric","value":"-1"}"#,
            r#"{"kind":"numeric","value":"+1"}"#,
            r#"{"kind":"name","name":"Nat","extra":true}"#,
            r#"{"kind":"application","function":{"kind":"name","name":"List"},"arguments":[]}"#,
            r#"{"kind":"arrow","left":{"kind":"name","name":"Nat"}}"#,
        ] {
            assert!(serde_json::from_str::<LeanType>(json).is_err(), "{json}");
        }
    }

    #[test]
    fn parser_and_ast_resource_boundaries() {
        let limits = TypeLimits {
            max_depth: 2,
            max_nodes: 3,
            max_bytes: 8,
        };
        LeanType::parse_with_limits("List Nat", limits).unwrap();
        for text in ["List  Nat", "((Nat))", "Nat × Int", "List Nat Int"] {
            assert!(LeanType::parse_with_limits(text, limits).is_err(), "{text}");
        }
        assert!(
            LeanType::parse_with_limits(
                "Nat",
                TypeLimits {
                    max_nodes: 0,
                    ..limits
                }
            )
            .is_err()
        );
        let too_deep = format!("{}Nat{}", "List (".repeat(65), ")".repeat(65));
        assert!(LeanType::parse(&too_deep).is_err());
        let wide = format!("F {}", "Nat ".repeat(4096));
        assert!(LeanType::parse(&wide).is_err());
        let huge = "A".repeat(65537);
        assert!(LeanType::parse(&huge).is_err());
        let ast = LeanType::Name { name: huge };
        assert!(ast.validate().is_err());
        assert!(serde_json::from_str::<LeanType>(&serde_json::to_string(&ast).unwrap()).is_err());
    }

    #[test]
    fn serde_shares_depth_nodes_and_numeric_byte_budgets() {
        let mut wire = r#"{"kind":"name","name":"Nat"}"#.to_owned();
        for _ in 0..65 {
            wire = format!(
                r#"{{"kind":"application","function":{{"kind":"name","name":"List"}},"arguments":[{wire}]}}"#
            );
        }
        assert!(serde_json::from_str::<LeanType>(&wire).is_err());
        assert!(serde_json::from_str::<ValueType>(&wire).is_err());
        let children = std::iter::repeat_n(r#"{"kind":"name","name":"Nat"}"#, 4096)
            .collect::<Vec<_>>()
            .join(",");
        let wide = format!(
            r#"{{"kind":"application","function":{{"kind":"name","name":"F"}},"arguments":[{children}]}}"#
        );
        assert!(serde_json::from_str::<LeanType>(&wide).is_err());
        let index = format!(r#"{{"kind":"numeric","value":"{}"}}"#, "9".repeat(65537));
        assert!(serde_json::from_str::<LeanType>(&index).is_err());
    }
}
