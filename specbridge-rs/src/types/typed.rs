//! Wire DTOs remain compatible; domain code consumes validated private types.
//!
//! ```compile_fail
//! use crate::types::typed::TaskId;
//! let id = TaskId(String::new()); // constructor field is private
//! ```
//!
//! LLM and Lean capacities are deliberately not interchangeable:
//! ```compile_fail
//! use crate::types::typed::{LlmConcurrency, LeanConcurrency};
//! fn set_llm_limit(_: LlmConcurrency) {}
//! set_llm_limit(LeanConcurrency::new(16).unwrap());
//! ```
//!
//! A Matrix-only condition cannot be passed to a Bridge method:
//! ```compile_fail
//! use crate::types::typed::{Method, MatrixCondition};
//! let method = Method::SpecBridge(MatrixCondition::NoBank);
//! ```
use crate::types::{PlanConfig, Project, PublicTask};
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct TaskId(String);

impl TaskId {
    pub fn new(value: impl Into<String>) -> Result<Self> {
        let value = value.into();
        ensure!(
            !value.trim().is_empty() && value == value.trim(),
            "task ID must be nonempty without surrounding whitespace"
        );
        ensure!(
            !value.chars().any(char::is_control),
            "task ID must not contain control characters"
        );
        Ok(Self(value))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}
impl TryFrom<String> for TaskId {
    type Error = anyhow::Error;
    fn try_from(value: String) -> Result<Self> {
        Self::new(value)
    }
}
impl From<TaskId> for String {
    fn from(value: TaskId) -> Self {
        value.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Vec<TaskId>", into = "Vec<TaskId>")]
pub struct Cohort(Vec<TaskId>);
impl Cohort {
    pub fn new(ids: Vec<TaskId>) -> Result<Self> {
        ensure!(!ids.is_empty(), "cohort must not be empty");
        let mut seen = HashSet::new();
        for id in &ids {
            ensure!(seen.insert(id), "duplicate task ID: {}", id.as_str());
        }
        Ok(Self(ids))
    }
    pub fn ids(&self) -> &[TaskId] {
        &self.0
    }
}
impl TryFrom<Vec<TaskId>> for Cohort {
    type Error = anyhow::Error;
    fn try_from(ids: Vec<TaskId>) -> Result<Self> {
        Self::new(ids)
    }
}
impl From<Cohort> for Vec<TaskId> {
    fn from(value: Cohort) -> Self {
        value.0
    }
}

/// LLM and Lean widths cannot be accidentally interchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "usize", into = "usize")]
pub struct LlmConcurrency(usize);
impl LlmConcurrency {
    pub fn new(value: usize) -> Result<Self> {
        ensure!(
            (1..=crate::types::LLM_HARD_CEILING).contains(&value),
            "LLM concurrency must be in 1..=32"
        );
        Ok(Self(value))
    }
    pub fn get(self) -> usize {
        self.0
    }
}
impl TryFrom<usize> for LlmConcurrency {
    type Error = anyhow::Error;
    fn try_from(value: usize) -> Result<Self> {
        Self::new(value)
    }
}
impl From<LlmConcurrency> for usize {
    fn from(value: LlmConcurrency) -> Self {
        value.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "usize", into = "usize")]
pub struct LeanConcurrency(usize);
impl LeanConcurrency {
    pub fn new(value: usize) -> Result<Self> {
        ensure!(
            (1..=crate::types::LEAN_DEFAULT_CONCURRENCY).contains(&value),
            "Lean concurrency must be in 1..=16"
        );
        Ok(Self(value))
    }
    pub fn get(self) -> usize {
        self.0
    }
}
impl TryFrom<usize> for LeanConcurrency {
    type Error = anyhow::Error;
    fn try_from(value: usize) -> Result<Self> {
        Self::new(value)
    }
}
impl From<LeanConcurrency> for usize {
    fn from(value: LeanConcurrency) -> Self {
        value.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BridgeCondition {
    Full,
    Direct,
    NoReconstruction,
    NoNlfpRefinement,
    NoComputableFeedback,
    NoCanonicalFeedback,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MatrixCondition {
    Full,
    Direct,
    MultiSample,
    ToolAssisted,
    Binary,
    NoBank,
    NoRegeneration,
    NoAdaptiveTests,
    FixedOrder,
    RandomSeparating,
}

/// Invalid project/condition pairs have no representation in this enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "project", content = "condition", rename_all = "snake_case")]
pub enum Method {
    SpecBridge(BridgeCondition),
    SpecMatrix(MatrixCondition),
}
impl Method {
    pub fn from_wire(project: Project, condition: &str) -> Result<Self> {
        let value = serde_json::Value::String(condition.to_owned());
        match project {
            Project::SpecBridge => Ok(Self::SpecBridge(serde_json::from_value(value)?)),
            Project::SpecMatrix => Ok(Self::SpecMatrix(serde_json::from_value(value)?)),
        }
    }
    pub fn condition_name(self) -> &'static str {
        match self {
            Self::SpecBridge(value) => match value {
                BridgeCondition::Full => "full",
                BridgeCondition::Direct => "direct",
                BridgeCondition::NoReconstruction => "no_reconstruction",
                BridgeCondition::NoNlfpRefinement => "no_nlfp_refinement",
                BridgeCondition::NoComputableFeedback => "no_computable_feedback",
                BridgeCondition::NoCanonicalFeedback => "no_canonical_feedback",
            },
            Self::SpecMatrix(value) => match value {
                MatrixCondition::Full => "full",
                MatrixCondition::Direct => "direct",
                MatrixCondition::MultiSample => "multi_sample",
                MatrixCondition::ToolAssisted => "tool_assisted",
                MatrixCondition::Binary => "binary",
                MatrixCondition::NoBank => "no_bank",
                MatrixCondition::NoRegeneration => "no_regeneration",
                MatrixCondition::NoAdaptiveTests => "no_adaptive_tests",
                MatrixCondition::FixedOrder => "fixed_order",
                MatrixCondition::RandomSeparating => "random_separating",
            },
        }
    }
}

/// Validated configuration cannot be mutated back into an invalid state.
#[derive(Debug, Clone)]
pub struct ValidatedPlanConfig {
    wire: PlanConfig,
    method: Method,
    cohort: Cohort,
    llm: LlmConcurrency,
    lean: LeanConcurrency,
}
impl TryFrom<PlanConfig> for ValidatedPlanConfig {
    type Error = anyhow::Error;
    fn try_from(wire: PlanConfig) -> Result<Self> {
        wire.validate()?;
        let method = Method::from_wire(wire.project, &wire.condition)?;
        let cohort = Cohort::new(
            wire.task_ids
                .iter()
                .map(|id| TaskId::new(id.clone()))
                .collect::<Result<_>>()?,
        )?;
        let llm = LlmConcurrency::new(wire.llm_concurrency)?;
        let lean = LeanConcurrency::new(wire.lean_concurrency)?;
        Ok(Self {
            wire,
            method,
            cohort,
            llm,
            lean,
        })
    }
}
impl ValidatedPlanConfig {
    pub fn method(&self) -> Method {
        self.method
    }
    pub fn cohort(&self) -> &Cohort {
        &self.cohort
    }
    pub fn llm_concurrency(&self) -> LlmConcurrency {
        self.llm
    }
    pub fn lean_concurrency(&self) -> LeanConcurrency {
        self.lean
    }
    pub fn wire(&self) -> &PlanConfig {
        &self.wire
    }
    pub fn into_wire(self) -> PlanConfig {
        self.wire
    }
}

#[derive(Debug, Clone)]
pub struct ValidatedPublicTask {
    wire: PublicTask,
    id: TaskId,
}
impl TryFrom<PublicTask> for ValidatedPublicTask {
    type Error = anyhow::Error;
    fn try_from(wire: PublicTask) -> Result<Self> {
        let id = TaskId::new(wire.id.clone())?;
        if wire.natural_language.trim().is_empty() || wire.signature.trim().is_empty() {
            bail!("public NL and signature must not be empty");
        }
        ensure!(
            wire.support_definitions
                .iter()
                .all(|definition| !definition.trim().is_empty()),
            "support definitions must not be empty strings"
        );
        Ok(Self { wire, id })
    }
}
impl ValidatedPublicTask {
    pub fn id(&self) -> &TaskId {
        &self.id
    }
    pub fn wire(&self) -> &PublicTask {
        &self.wire
    }
    pub fn into_wire(self) -> PublicTask {
        self.wire
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn deserialization_cannot_bypass_invariants() {
        for text in ["\"\"", "\" spaced \"", "\"line\\nfeed\""] {
            assert!(serde_json::from_str::<TaskId>(text).is_err());
        }
        assert!(serde_json::from_str::<Cohort>("[]").is_err());
        assert!(serde_json::from_str::<Cohort>("[\"x\",\"x\"]").is_err());
        assert!(serde_json::from_str::<LlmConcurrency>("129").is_err());
        assert!(serde_json::from_str::<LeanConcurrency>("17").is_err());
    }
    #[test]
    fn project_condition_pairs_are_exhaustive() {
        assert!(Method::from_wire(Project::SpecMatrix, "no_reconstruction").is_err());
        assert!(Method::from_wire(Project::SpecBridge, "no_bank").is_err());
        let method = Method::from_wire(Project::SpecMatrix, "fixed_order").unwrap();
        assert_eq!(method.condition_name(), "fixed_order");
    }
    #[test]
    fn cohort_preserves_order_and_roundtrips() {
        let value: Cohort = serde_json::from_str("[\"b\",\"a\"]").unwrap();
        assert_eq!(value.ids()[0].as_str(), "b");
        assert_eq!(serde_json::to_string(&value).unwrap(), "[\"b\",\"a\"]");
    }
}
