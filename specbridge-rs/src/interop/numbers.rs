//! Exact unbounded integers/rationals and the finite binary64 value contract.

use anyhow::{Result, ensure};
pub use num_bigint::{BigInt, BigUint};
pub use num_rational::BigRational;
use serde::{Deserialize, Serialize};

/// Finite IEEE-754 binary64. Construction and deserialization both reject NaN/infinity.
/// This is distinct from an exact `BigRational`; no implicit numeric coercion is provided.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "f64", into = "f64")]
pub struct FiniteFloat(f64);

impl FiniteFloat {
    pub fn new(value: f64) -> Result<Self> {
        ensure!(
            value.is_finite(),
            "Float must be finite (NaN and infinity are unsupported)"
        );
        Ok(Self(value))
    }

    pub fn get(self) -> f64 {
        self.0
    }
}

impl TryFrom<f64> for FiniteFloat {
    type Error = anyhow::Error;

    fn try_from(value: f64) -> Result<Self> {
        Self::new(value)
    }
}

impl From<FiniteFloat> for f64 {
    fn from(value: FiniteFloat) -> Self {
        value.get()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde::de::value::{Error, F64Deserializer};

    #[test]
    fn finite_float_invariant_including_deserialization() {
        for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(FiniteFloat::new(value).is_err());
            assert!(FiniteFloat::deserialize(F64Deserializer::<Error>::new(value)).is_err());
        }
        for value in [0.0, -0.0, f64::MAX, f64::MIN_POSITIVE, f64::from_bits(1)] {
            let number = FiniteFloat::new(value).unwrap();
            assert_eq!(number.get().to_bits(), value.to_bits());
            let json = serde_json::to_string(&number).unwrap();
            let restored: FiniteFloat = serde_json::from_str(&json).unwrap();
            assert_eq!(restored.get().to_bits(), value.to_bits());
        }
        for json in [
            "null",
            "NaN",
            "Infinity",
            "-Infinity",
            "1e9999",
            "\"NaN\"",
            "{\"0\":1}",
        ] {
            assert!(serde_json::from_str::<FiniteFloat>(json).is_err(), "{json}");
        }
    }

    #[test]
    fn unbounded_exact_number_mappings() {
        let nat: BigUint = "12345678901234567890123456789012345678901234567890"
            .parse()
            .unwrap();
        let int = -BigInt::from(nat.clone());
        let rat = BigRational::new(int.clone(), BigInt::from(7));
        assert_eq!(
            serde_json::from_str::<BigUint>(&serde_json::to_string(&nat).unwrap()).unwrap(),
            nat
        );
        assert_eq!(
            serde_json::from_str::<BigInt>(&serde_json::to_string(&int).unwrap()).unwrap(),
            int
        );
        assert_eq!(
            serde_json::from_str::<BigRational>(&serde_json::to_string(&rat).unwrap()).unwrap(),
            rat
        );
    }
}
