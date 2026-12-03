//! Deterministic, type-preserving negative output construction.
//! A different output is only a candidate negative; the reference Lean
//! specification must still prove its polarity before admission.
use super::{RawValue, TypeDesc, TypeExpr, TypedValue};
use anyhow::Result;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use serde_json::Value;

fn default_raw(ty: &TypeExpr) -> Option<RawValue> {
    Some(match ty {
        TypeExpr::Unit => RawValue::Unit,
        TypeExpr::Bool => RawValue::Bool(false),
        TypeExpr::Nat => RawValue::Nat(BigUint::from(0u8)),
        TypeExpr::Int => RawValue::Int(BigInt::from(0)),
        TypeExpr::UInt8 => RawValue::UInt8(0),
        TypeExpr::Fin { bound } if bound.parse::<BigUint>().ok()? > BigUint::from(0u8) => {
            RawValue::Fin(BigUint::from(0u8))
        }
        TypeExpr::Fin { .. } => return None,
        TypeExpr::Rat => RawValue::Rat(BigRational::from_integer(BigInt::from(0))),
        TypeExpr::Float => RawValue::Float(super::FiniteFloat::new(0.0).ok()?),
        TypeExpr::String => RawValue::String(String::new()),
        TypeExpr::Char => RawValue::Char('a'),
        TypeExpr::List { .. } => RawValue::List(vec![]),
        TypeExpr::Array { .. } => RawValue::Array(vec![]),
        TypeExpr::Option { .. } => RawValue::Option(None),
        TypeExpr::Product { left, right } => {
            RawValue::Product(Box::new(default_raw(left)?), Box::new(default_raw(right)?))
        }
        TypeExpr::HashMap { .. } => RawValue::HashMap(vec![]),
    })
}

fn changed_raw(ty: &TypeExpr, raw: &RawValue) -> Option<RawValue> {
    Some(match (ty, raw) {
        (TypeExpr::Unit, _) => return None,
        (TypeExpr::Bool, RawValue::Bool(value)) => RawValue::Bool(!value),
        (TypeExpr::Nat, RawValue::Nat(value)) => RawValue::Nat(if *value == BigUint::from(0u8) {
            BigUint::from(1u8)
        } else {
            BigUint::from(0u8)
        }),
        (TypeExpr::Int, RawValue::Int(value)) => RawValue::Int(if *value == BigInt::from(0) {
            BigInt::from(1)
        } else {
            BigInt::from(0)
        }),
        (TypeExpr::UInt8, RawValue::UInt8(value)) => {
            RawValue::UInt8(if *value == 0 { 1 } else { 0 })
        }
        (TypeExpr::Fin { bound }, RawValue::Fin(value)) => {
            if bound.parse::<BigUint>().ok()? <= BigUint::from(1u8) {
                return None;
            }
            RawValue::Fin(if *value == BigUint::from(0u8) {
                BigUint::from(1u8)
            } else {
                BigUint::from(0u8)
            })
        }
        (TypeExpr::Rat, RawValue::Rat(value)) => RawValue::Rat(BigRational::from_integer(
            BigInt::from(if *value == BigRational::from_integer(BigInt::from(0)) {
                1
            } else {
                0
            }),
        )),
        (TypeExpr::Float, RawValue::Float(value)) => RawValue::Float(
            super::FiniteFloat::new(if value.get() == 0.0 { 1.0 } else { 0.0 }).ok()?,
        ),
        (TypeExpr::String, RawValue::String(value)) => RawValue::String(if value.is_empty() {
            "x".into()
        } else {
            String::new()
        }),
        (TypeExpr::Char, RawValue::Char(value)) => {
            RawValue::Char(if *value == 'a' { 'b' } else { 'a' })
        }
        (TypeExpr::List { element }, RawValue::List(values)) => {
            RawValue::List(if values.is_empty() {
                vec![default_raw(element)?]
            } else {
                vec![]
            })
        }
        (TypeExpr::Array { element }, RawValue::Array(values)) => {
            RawValue::Array(if values.is_empty() {
                vec![default_raw(element)?]
            } else {
                vec![]
            })
        }
        (TypeExpr::Option { value }, RawValue::Option(inner)) => {
            RawValue::Option(if inner.is_some() {
                None
            } else {
                Some(Box::new(default_raw(value)?))
            })
        }
        (TypeExpr::Product { left, .. }, RawValue::Product(a, b)) => {
            RawValue::Product(Box::new(changed_raw(left, a)?), b.clone())
        }
        (TypeExpr::HashMap { key, value }, RawValue::HashMap(entries)) => {
            RawValue::HashMap(if entries.is_empty() {
                vec![(default_raw(key)?, default_raw(value)?)]
            } else {
                vec![]
            })
        }
        _ => return None,
    })
}

pub fn mutate_output(desc: &TypeDesc, original: &TypedValue) -> Result<Option<Value>> {
    let Some(changed) = changed_raw(&desc.result, original.raw()) else {
        return Ok(None);
    };
    let changed = TypedValue::new(desc.result_value_type()?, changed)?;
    if changed == *original {
        return Ok(None);
    }
    Ok(Some(changed.to_python()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn changes_bool_and_product_without_crossing_types() {
        for result in [
            TypeExpr::Bool,
            TypeExpr::Product {
                left: Box::new(TypeExpr::Nat),
                right: Box::new(TypeExpr::String),
            },
        ] {
            let desc = TypeDesc::function(vec![], result.clone());
            let original = TypedValue::new(
                desc.result_value_type().unwrap(),
                default_raw(&result).unwrap(),
            )
            .unwrap();
            let changed = mutate_output(&desc, &original).unwrap().unwrap();
            let decoded =
                TypedValue::from_point(&desc.result_value_type().unwrap(), changed).unwrap();
            assert_ne!(decoded, original);
        }
    }
    #[test]
    fn singleton_fin_and_unit_have_no_fabricated_negative() {
        for result in [TypeExpr::Unit, TypeExpr::Fin { bound: "1".into() }] {
            let desc = TypeDesc::function(vec![], result.clone());
            let original = TypedValue::new(
                desc.result_value_type().unwrap(),
                default_raw(&result).unwrap(),
            )
            .unwrap();
            assert!(mutate_output(&desc, &original).unwrap().is_none());
        }
    }
}
