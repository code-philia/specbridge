//! The closed, cross-language task type DSL.
//!
//! This is deliberately narrower than Lean's syntax AST. It describes only
//! executable data values and function signatures used by dataset tasks.
use crate::interop::{
    types::{LeanType, ValueType},
    value::TypedValue,
};
use anyhow::{Result, ensure};
use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum TypeExpr {
    Unit,
    Bool,
    Nat,
    Int,
    UInt8,
    Rat,
    Float,
    String,
    Char,
    List {
        element: Box<TypeExpr>,
    },
    Array {
        element: Box<TypeExpr>,
    },
    Product {
        left: Box<TypeExpr>,
        right: Box<TypeExpr>,
    },
    Option {
        value: Box<TypeExpr>,
    },
    HashMap {
        key: Box<TypeExpr>,
        value: Box<TypeExpr>,
    },
    Fin {
        bound: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypeDesc {
    pub kind: String,
    pub arguments: Vec<TypeExpr>,
    pub result: Box<TypeExpr>,
}

impl TypeDesc {
    pub fn function(arguments: Vec<TypeExpr>, result: TypeExpr) -> Self {
        Self {
            kind: "Function".into(),
            arguments,
            result: Box::new(result),
        }
    }

    pub fn validate(&self) -> Result<()> {
        ensure!(self.kind == "Function", "TypeDesc kind must be Function");
        ensure!(self.arguments.len() <= 64, "too many function arguments");
        for ty in self
            .arguments
            .iter()
            .chain(std::iter::once(self.result.as_ref()))
        {
            ty.validate(0)?;
            ty.to_value_type()?.validate_codec()?;
        }
        Ok(())
    }

    pub fn from_value_types(arguments: Vec<ValueType>, result: ValueType) -> Result<Self> {
        for ty in arguments.iter().chain(std::iter::once(&result)) {
            ty.validate_codec()?;
        }
        let desc = Self::function(
            arguments
                .into_iter()
                .map(|ty| TypeExpr::from_value_type(&ty))
                .collect::<Vec<_>>(),
            TypeExpr::from_value_type(&result),
        );
        desc.validate()?;
        Ok(desc)
    }

    pub fn argument_value_types(&self) -> Result<Vec<ValueType>> {
        self.validate()?;
        self.arguments.iter().map(TypeExpr::to_value_type).collect()
    }

    pub fn result_value_type(&self) -> Result<ValueType> {
        self.validate()?;
        self.result.to_value_type()
    }

    /// Validate both sides of one task point against this exact function type.
    pub fn decode_point(
        &self,
        arguments: &[Json],
        output: &Json,
    ) -> Result<(Vec<TypedValue>, TypedValue)> {
        let arguments = self.decode_arguments(arguments)?;
        let output = TypedValue::from_point(&self.result_value_type()?, output.clone())?;
        Ok((arguments, output))
    }
    pub fn decode_arguments(&self, arguments: &[Json]) -> Result<Vec<TypedValue>> {
        let types = self.argument_value_types()?;
        ensure!(arguments.len() == types.len(), "task input arity mismatch");
        types
            .iter()
            .zip(arguments)
            .map(|(ty, value)| TypedValue::from_point(ty, value.clone()))
            .collect::<Result<Vec<_>>>()
    }
}

impl TypeExpr {
    pub fn validate(&self, depth: usize) -> Result<()> {
        ensure!(depth <= 64, "type DSL nesting limit exceeded");
        match self {
            Self::List { element } | Self::Array { element } | Self::Option { value: element } => {
                element.validate(depth + 1)
            }
            Self::Product { left, right }
            | Self::HashMap {
                key: left,
                value: right,
            } => {
                left.validate(depth + 1)?;
                right.validate(depth + 1)
            }
            Self::Fin { bound } => {
                let n: BigUint = bound.parse()?;
                let _ = n;
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub fn from_value_type(value: &ValueType) -> Self {
        match value {
            ValueType::Nat => Self::Nat,
            ValueType::Int => Self::Int,
            ValueType::UInt8 => Self::UInt8,
            ValueType::Rat => Self::Rat,
            ValueType::Float => Self::Float,
            ValueType::Bool => Self::Bool,
            ValueType::Char => Self::Char,
            ValueType::String => Self::String,
            ValueType::Unit => Self::Unit,
            ValueType::List(t) => Self::List {
                element: Box::new(Self::from_value_type(t)),
            },
            ValueType::Array(t) => Self::Array {
                element: Box::new(Self::from_value_type(t)),
            },
            ValueType::Option(t) => Self::Option {
                value: Box::new(Self::from_value_type(t)),
            },
            ValueType::Product(a, b) => Self::Product {
                left: Box::new(Self::from_value_type(a)),
                right: Box::new(Self::from_value_type(b)),
            },
            ValueType::HashMap(k, v) => Self::HashMap {
                key: Box::new(Self::from_value_type(k)),
                value: Box::new(Self::from_value_type(v)),
            },
            ValueType::Fin(n) => Self::Fin {
                bound: n.to_string(),
            },
        }
    }

    pub fn to_value_type(&self) -> Result<ValueType> {
        self.validate(0)?;
        Ok(match self {
            Self::Unit => ValueType::Unit,
            Self::Bool => ValueType::Bool,
            Self::Nat => ValueType::Nat,
            Self::Int => ValueType::Int,
            Self::UInt8 => ValueType::UInt8,
            Self::Rat => ValueType::Rat,
            Self::Float => ValueType::Float,
            Self::String => ValueType::String,
            Self::Char => ValueType::Char,
            Self::List { element } => ValueType::List(Box::new(element.to_value_type()?)),
            Self::Array { element } => ValueType::Array(Box::new(element.to_value_type()?)),
            Self::Product { left, right } => ValueType::Product(
                Box::new(left.to_value_type()?),
                Box::new(right.to_value_type()?),
            ),
            Self::Option { value } => ValueType::Option(Box::new(value.to_value_type()?)),
            Self::HashMap { key, value } => ValueType::HashMap(
                Box::new(key.to_value_type()?),
                Box::new(value.to_value_type()?),
            ),
            Self::Fin { bound } => ValueType::Fin(bound.parse()?),
        })
    }

    pub fn from_lean_type(ty: &LeanType) -> Result<Self> {
        Ok(Self::from_value_type(&ValueType::try_from(ty)?))
    }
}

impl TryFrom<TypeDesc> for Vec<ValueType> {
    type Error = anyhow::Error;
    fn try_from(value: TypeDesc) -> Result<Self> {
        value.argument_value_types()
    }
}

pub fn type_expr_kind_supported(ty: &TypeExpr) -> bool {
    ty.validate(0).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn function_type_round_trips_through_value_codec() {
        let desc = TypeDesc::function(
            vec![TypeExpr::List {
                element: Box::new(TypeExpr::Rat),
            }],
            TypeExpr::Product {
                left: Box::new(TypeExpr::Int),
                right: Box::new(TypeExpr::Int),
            },
        );
        desc.validate().unwrap();
        let args = desc.argument_value_types().unwrap();
        assert_eq!(args.len(), 1);
        assert_eq!(desc.result_value_type().unwrap().to_lean(), "Int × Int");
        let json = serde_json::to_string(&desc).unwrap();
        let decoded: TypeDesc = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded, desc);
    }

    #[test]
    fn unsupported_or_malformed_types_are_rejected() {
        let bad = TypeExpr::Fin {
            bound: "not-a-number".into(),
        };
        assert!(bad.validate(0).is_err());
    }
}
