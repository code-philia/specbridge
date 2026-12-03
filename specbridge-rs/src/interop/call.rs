//! Typed task call: arity and each argument type are validated from one TypeDesc.
use crate::interop::{TypeDesc, TypedValue, literal::python_to_lean};
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;

/// The one public value handle for task inputs/outputs.
pub type Value = TypedValue;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedCall {
    pub signature: TypeDesc,
    pub arguments: Vec<TypedValue>,
}

impl TypedCall {
    pub fn new(signature: TypeDesc, arguments: Vec<TypedValue>) -> Result<Self> {
        signature.validate()?;
        let types = signature.argument_value_types()?;
        ensure!(types.len() == arguments.len(), "argument arity mismatch");
        for (expected, actual) in types.iter().zip(&arguments) {
            ensure!(
                actual.value_type() == expected,
                "argument type mismatch: expected {expected}, got {}",
                actual.value_type()
            );
        }
        Ok(Self {
            signature,
            arguments,
        })
    }

    pub fn from_json(signature: TypeDesc, values: Vec<Json>) -> Result<Self> {
        let types = signature.argument_value_types()?;
        ensure!(types.len() == values.len(), "argument arity mismatch");
        let arguments = types
            .iter()
            .zip(values)
            .map(|(ty, value)| TypedValue::from_python(ty, value))
            .collect::<Result<Vec<_>>>()?;
        Self::new(signature, arguments)
    }

    pub fn to_json(&self) -> Vec<Json> {
        self.arguments.iter().map(TypedValue::to_python).collect()
    }

    pub fn to_lean_literals(&self) -> Result<Vec<String>> {
        self.arguments.iter().map(python_to_lean).collect()
    }
}
