//! Explicit Rust representations for the executable Lean value fragment.
//!
//! Rust types select their Lean type statically: `Vec<T>` is a List and
//! `LeanArray<T>` is an Array. Python wire tags alone cannot recover these choices.
//! Implementations must preserve values and, when used as map keys, equality.
//! Hash maps use `TypedValue`'s canonical map representation; Rust iteration order
//! is unspecified. Unsupported key types and lossy key conversions are errors.

use crate::interop::{
    numbers::{BigInt, BigRational, BigUint, FiniteFloat},
    types::ValueType,
    value::{RawValue, TypedValue},
};
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, hash::Hash};

/// A native representation with an explicit, statically selected Lean type.
///
/// Implementations must validate through `TypedValue::new` and reject a different
/// complete type on extraction, including the element types of empty containers.
pub trait LeanRepr: Sized {
    fn lean_type() -> ValueType;
    fn into_lean(self) -> Result<TypedValue>;
    fn from_lean(value: &TypedValue) -> Result<Self>;
}

fn checked<T: LeanRepr>(value: &TypedValue) -> Result<&RawValue> {
    ensure!(
        value.value_type() == &T::lean_type(),
        "expected {}, got {}",
        T::lean_type(),
        value.value_type()
    );
    Ok(value.raw())
}

fn encode<T: LeanRepr>(value: T) -> Result<RawValue> {
    let value = value.into_lean()?;
    checked::<T>(&value)?;
    Ok(value.raw().clone())
}

fn decode<T: LeanRepr>(raw: &RawValue) -> Result<T> {
    T::from_lean(&TypedValue::new(T::lean_type(), raw.clone())?)
}

macro_rules! scalar {
    ($native:ty, $kind:ident) => {
        impl LeanRepr for $native {
            fn lean_type() -> ValueType {
                ValueType::$kind
            }
            fn into_lean(self) -> Result<TypedValue> {
                TypedValue::new(Self::lean_type(), RawValue::$kind(self))
            }
            fn from_lean(value: &TypedValue) -> Result<Self> {
                match checked::<Self>(value)? {
                    RawValue::$kind(value) => Ok(value.clone()),
                    _ => bail!("invalid payload for {}", Self::lean_type()),
                }
            }
        }
    };
}
scalar!(bool, Bool);
scalar!(char, Char);
scalar!(String, String);
scalar!(u8, UInt8);
scalar!(BigUint, Nat);
scalar!(BigInt, Int);
scalar!(BigRational, Rat);
scalar!(FiniteFloat, Float);

impl LeanRepr for () {
    fn lean_type() -> ValueType {
        ValueType::Unit
    }
    fn into_lean(self) -> Result<TypedValue> {
        TypedValue::new(Self::lean_type(), RawValue::Unit)
    }
    fn from_lean(value: &TypedValue) -> Result<Self> {
        match checked::<Self>(value)? {
            RawValue::Unit => Ok(()),
            _ => bail!("invalid Unit payload"),
        }
    }
}

macro_rules! integer {
    ($native:ty, $big:ty, $kind:ident) => {
        impl LeanRepr for $native {
            fn lean_type() -> ValueType {
                ValueType::$kind
            }
            fn into_lean(self) -> Result<TypedValue> {
                TypedValue::new(Self::lean_type(), RawValue::$kind(<$big>::from(self)))
            }
            fn from_lean(value: &TypedValue) -> Result<Self> {
                match checked::<Self>(value)? {
                    RawValue::$kind(value) => Self::try_from(value).map_err(|_| {
                        anyhow::anyhow!("{} is outside {} range", value, stringify!($native))
                    }),
                    _ => bail!("invalid payload for {}", Self::lean_type()),
                }
            }
        }
    };
}
integer!(i64, BigInt, Int);
integer!(i128, BigInt, Int);
integer!(u64, BigUint, Nat);
integer!(u128, BigUint, Nat);

/// Explicit Lean Array, distinct from the List representation of `Vec<T>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct LeanArray<T>(pub Vec<T>);

macro_rules! sequence {
    ($native:ty, $kind:ident, $items:expr, $wrap:expr) => {
        impl<T: LeanRepr> LeanRepr for $native {
            fn lean_type() -> ValueType {
                ValueType::$kind(Box::new(T::lean_type()))
            }
            fn into_lean(self) -> Result<TypedValue> {
                let items: Vec<T> = ($items)(self);
                let raw = items.into_iter().map(encode).collect::<Result<_>>()?;
                TypedValue::new(Self::lean_type(), RawValue::$kind(raw))
            }
            fn from_lean(value: &TypedValue) -> Result<Self> {
                match checked::<Self>(value)? {
                    RawValue::$kind(items) => {
                        let items = items.iter().map(decode).collect::<Result<Vec<T>>>()?;
                        Ok(($wrap)(items))
                    }
                    _ => bail!("invalid sequence payload"),
                }
            }
        }
    };
}
sequence!(Vec<T>, List, |v| v, |v| v);
sequence!(LeanArray<T>, Array, |v: LeanArray<T>| v.0, LeanArray);

impl<T: LeanRepr> LeanRepr for Option<T> {
    fn lean_type() -> ValueType {
        ValueType::Option(Box::new(T::lean_type()))
    }
    fn into_lean(self) -> Result<TypedValue> {
        let raw = self.map(|v| encode(v).map(Box::new)).transpose()?;
        TypedValue::new(Self::lean_type(), RawValue::Option(raw))
    }
    fn from_lean(value: &TypedValue) -> Result<Self> {
        match checked::<Self>(value)? {
            RawValue::Option(raw) => raw.as_deref().map(decode).transpose(),
            _ => bail!("invalid Option payload"),
        }
    }
}

impl<A: LeanRepr, B: LeanRepr> LeanRepr for (A, B) {
    fn lean_type() -> ValueType {
        ValueType::Product(Box::new(A::lean_type()), Box::new(B::lean_type()))
    }
    fn into_lean(self) -> Result<TypedValue> {
        TypedValue::new(
            Self::lean_type(),
            RawValue::Product(Box::new(encode(self.0)?), Box::new(encode(self.1)?)),
        )
    }
    fn from_lean(value: &TypedValue) -> Result<Self> {
        match checked::<Self>(value)? {
            RawValue::Product(a, b) => Ok((decode(a)?, decode(b)?)),
            _ => bail!("invalid Product payload"),
        }
    }
}

impl<K: LeanRepr + Eq + Hash, V: LeanRepr> LeanRepr for HashMap<K, V> {
    fn lean_type() -> ValueType {
        ValueType::HashMap(Box::new(K::lean_type()), Box::new(V::lean_type()))
    }
    fn into_lean(self) -> Result<TypedValue> {
        let count = self.len();
        let entries = self
            .into_iter()
            .map(|(k, v)| Ok((encode(k)?, encode(v)?)))
            .collect::<Result<_>>()?;
        let value = TypedValue::new(Self::lean_type(), RawValue::HashMap(entries))?;
        if let RawValue::HashMap(entries) = value.raw() {
            ensure!(
                entries.len() == count,
                "native map keys collapse under Lean equality"
            );
        }
        Ok(value)
    }
    fn from_lean(value: &TypedValue) -> Result<Self> {
        match checked::<Self>(value)? {
            RawValue::HashMap(entries) => {
                let mut result = HashMap::with_capacity(entries.len());
                for (k, v) in entries {
                    ensure!(
                        result.insert(decode(k)?, decode(v)?).is_none(),
                        "Lean map keys collapse under Rust equality"
                    );
                }
                Ok(result)
            }
            _ => bail!("invalid HashMap payload"),
        }
    }
}

/// A validated inhabitant of `Fin N`. `Fin<0>` has no inhabitants.
/// The value remains unbounded on the wire; this static wrapper selects a u64 bound.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(try_from = "BigUint", into = "BigUint")]
pub struct Fin<const N: u64>(BigUint);

impl<const N: u64> Fin<N> {
    pub fn new(value: BigUint) -> Result<Self> {
        ensure!(
            value < BigUint::from(N),
            "Fin value must be below bound {N}"
        );
        Ok(Self(value))
    }
    pub fn get(&self) -> &BigUint {
        &self.0
    }
}
impl<const N: u64> TryFrom<BigUint> for Fin<N> {
    type Error = anyhow::Error;
    fn try_from(value: BigUint) -> Result<Self> {
        Self::new(value)
    }
}
impl<const N: u64> From<Fin<N>> for BigUint {
    fn from(value: Fin<N>) -> Self {
        value.0
    }
}
impl<const N: u64> LeanRepr for Fin<N> {
    fn lean_type() -> ValueType {
        ValueType::Fin(BigUint::from(N))
    }
    fn into_lean(self) -> Result<TypedValue> {
        TypedValue::new(Self::lean_type(), RawValue::Fin(self.0))
    }
    fn from_lean(value: &TypedValue) -> Result<Self> {
        match checked::<Self>(value)? {
            RawValue::Fin(value) => Self::new(value.clone()),
            _ => bail!("invalid Fin payload"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roundtrip<T: LeanRepr + PartialEq + std::fmt::Debug + Clone>(native: T) -> Result<()> {
        let value = native.clone().into_lean()?;
        assert_eq!(value.value_type(), &T::lean_type());
        assert_eq!(T::from_lean(&value)?, native);
        let wire = serde_json::to_string(&value)?;
        let restored: TypedValue = serde_json::from_str(&wire)?;
        assert_eq!(T::from_lean(&restored)?, native);
        Ok(())
    }

    #[test]
    fn scalar_and_unbounded_roundtrips() -> Result<()> {
        roundtrip(true)?;
        roundtrip('🦀')?;
        roundtrip("a\0\nλ🦀".to_owned())?;
        roundtrip(())?;
        roundtrip(u8::MAX)?;
        roundtrip(BigUint::from(1_u8) << 300_usize)?;
        roundtrip(-(BigInt::from(1_u8) << 300_usize))?;
        roundtrip(BigRational::new(BigInt::from(-42), BigInt::from(30)))?;
        for n in [0.0, -0.0, f64::MAX, f64::from_bits(1)] {
            let value = FiniteFloat::new(n)?.into_lean()?;
            assert_eq!(FiniteFloat::from_lean(&value)?.get().to_bits(), n.to_bits());
            let restored: TypedValue = serde_json::from_str(&serde_json::to_string(&value)?)?;
            assert_eq!(
                FiniteFloat::from_lean(&restored)?.get().to_bits(),
                n.to_bits()
            );
        }
        Ok(())
    }

    #[test]
    fn integer_ranges_are_checked() -> Result<()> {
        roundtrip(i64::MIN)?;
        roundtrip(i64::MAX)?;
        roundtrip(i128::MIN)?;
        roundtrip(i128::MAX)?;
        roundtrip(0_u64)?;
        roundtrip(u64::MAX)?;
        roundtrip(0_u128)?;
        roundtrip(u128::MAX)?;
        for n in [
            BigInt::from(i128::MIN) - BigInt::from(1),
            BigInt::from(i128::MAX) + BigInt::from(1),
        ] {
            assert!(i128::from_lean(&n.into_lean()?).is_err());
        }
        for n in [
            BigInt::from(i64::MIN) - BigInt::from(1),
            BigInt::from(i64::MAX) + BigInt::from(1),
        ] {
            assert!(i64::from_lean(&n.into_lean()?).is_err());
        }
        assert!(
            u64::from_lean(&(BigUint::from(u64::MAX) + BigUint::from(1_u8)).into_lean()?).is_err()
        );
        assert!(
            u128::from_lean(&(BigUint::from(u128::MAX) + BigUint::from(1_u8)).into_lean()?)
                .is_err()
        );
        assert!(u64::from_lean(&(-1_i64).into_lean()?).is_err());
        assert!(u8::from_lean(&255_u64.into_lean()?).is_err());
        Ok(())
    }

    #[test]
    fn containers_keep_complete_types() -> Result<()> {
        roundtrip(vec![Some(("λ".to_owned(), 42_i128)), None])?;
        roundtrip(Some(None::<u64>))?;
        roundtrip(None::<Option<u64>>)?;
        roundtrip(LeanArray(vec![vec![1_u8, 2], vec![]]))?;
        roundtrip(Vec::<bool>::new())?;
        let list = Vec::<bool>::new().into_lean()?;
        assert!(Vec::<u8>::from_lean(&list).is_err());
        assert!(LeanArray::<bool>::from_lean(&list).is_err());
        let none = None::<bool>.into_lean()?;
        assert!(Option::<u8>::from_lean(&none).is_err());
        assert!(String::from_lean(&'x'.into_lean()?).is_err());
        Ok(())
    }

    #[test]
    fn fin_construction_extraction_and_serde_enforce_bound() -> Result<()> {
        assert!(Fin::<0>::new(BigUint::from(0_u8)).is_err());
        assert!(Fin::<5>::new(BigUint::from(5_u8)).is_err());
        assert!(Fin::<5>::new(BigUint::from(1_u8) << 200_usize).is_err());
        let fin = Fin::<5>::new(BigUint::from(4_u8))?;
        assert_eq!(fin.get(), &BigUint::from(4_u8));
        roundtrip(fin.clone())?;
        assert!(Fin::<6>::from_lean(&fin.clone().into_lean()?).is_err());
        let restored: Fin<5> = serde_json::from_str(&serde_json::to_string(&fin)?)?;
        assert_eq!(restored, fin);
        let bad = serde_json::to_string(&BigUint::from(5_u8))?;
        assert!(serde_json::from_str::<Fin<5>>(&bad).is_err());
        Ok(())
    }

    #[test]
    fn maps_use_canonical_values_and_reject_unsupported_keys() -> Result<()> {
        let a = HashMap::from([((Some(1_u64), 'a'), vec![2_i64]), ((None, 'b'), vec![])]);
        roundtrip(a)?;
        roundtrip(HashMap::<String, u8>::new())?;
        let a = HashMap::from([("z".to_owned(), 1_u8), ("a".to_owned(), 2)]).into_lean()?;
        let b = HashMap::from([("a".to_owned(), 2_u8), ("z".to_owned(), 1)]).into_lean()?;
        assert_eq!(a, b);
        assert!(HashMap::<String, bool>::from_lean(&a).is_err());
        assert!(HashMap::from([(vec![true], 1_u8)]).into_lean().is_err());
        assert!(HashMap::<Vec<bool>, u8>::new().into_lean().is_err());
        Ok(())
    }

    #[test]
    fn invalid_native_rational_is_rejected_by_shared_validation() {
        let bad = BigRational::new_raw(BigInt::from(1), BigInt::from(0));
        assert!(bad.into_lean().is_err());
    }
}
