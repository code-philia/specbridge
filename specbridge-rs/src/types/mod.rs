//! Shared contracts. No private reference is part of a method input.

use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

pub mod typed;

pub const PLAN_SCHEMA: &str = "rust-plan/v1";
pub const LLM_DEFAULT_CONCURRENCY: usize = 32;
pub const LLM_HARD_CEILING: usize = 32;
pub const LEAN_DEFAULT_CONCURRENCY: usize = 16;
pub const SHARED_LLM_SLOT_DIRECTORY: &str = "/tmp/nlspec-llm-slots";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Project {
    SpecBridge,
    SpecMatrix,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Dataset {
    Clever,
    CleverImproved,
    VerinaOriginal,
}

/// This type deliberately cannot carry reference implementations or gold labels.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicTask {
    pub id: String,
    pub natural_language: String,
    pub signature: String,
    pub support_definitions: Vec<String>,
}

impl PublicTask {
    pub fn type_desc(&self) -> Result<crate::interop::TypeDesc> {
        crate::datasets::type_desc_from_signature(&self.signature)
    }
}

/// Evidence channels are not interchangeable correctness metrics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceKind {
    Compilation,
    LlmJudgment,
    FiniteExecution,
    KernelProof,
    NativeDecide,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceOutcome {
    Supported,
    Refuted,
    Unknown,
    InfrastructureError,
    NotAttempted,
}

/// A migration-only plan, NOT an existing Python run/config/checkpoint schema.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanConfig {
    pub schema: String,
    pub project: Project,
    pub dataset: Dataset,
    pub condition: String,
    pub seed: u64,
    pub task_ids: Vec<String>,
    pub max_feedback_rounds: u32,
    #[serde(default = "default_llm_concurrency")]
    pub llm_concurrency: usize,
    #[serde(default = "default_lean_concurrency")]
    pub lean_concurrency: usize,
}

fn default_llm_concurrency() -> usize {
    LLM_DEFAULT_CONCURRENCY
}

fn default_lean_concurrency() -> usize {
    LEAN_DEFAULT_CONCURRENCY
}

impl PlanConfig {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.schema == PLAN_SCHEMA,
            "expected schema {PLAN_SCHEMA}; Python configs are not accepted"
        );
        ensure!(
            !self.condition.trim().is_empty(),
            "condition must not be empty"
        );
        ensure!(
            !self.task_ids.is_empty(),
            "task_ids must preserve an explicit nonempty cohort"
        );
        let mut seen = HashSet::new();
        for id in &self.task_ids {
            ensure!(
                !id.trim().is_empty() && id == id.trim(),
                "task IDs must be nonempty and have no surrounding whitespace"
            );
            ensure!(seen.insert(id), "duplicate task ID: {id}");
        }
        ensure!(
            (1..=LLM_HARD_CEILING).contains(&self.llm_concurrency),
            "LLM concurrency must be in 1..=32"
        );
        ensure!(
            (1..=LEAN_DEFAULT_CONCURRENCY).contains(&self.lean_concurrency),
            "Lean concurrency must be in 1..=16"
        );
        Ok(())
    }
}

/// Stages describe work still to migrate; listing one does not execute it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    FreezeInputs,
    PrepareFixedEvaluation,
    Train,
    Forward,
    DirectGeneration,
    Analyze,
    GenerateCandidates,
    PublicToolChecks,
    GenerateTests,
    BuildMatrix,
    Feedback,
    Rank,
    ValidateSelected,
    PersistFinal,
    IndependentEvaluation,
    Metrics,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExperimentPlan {
    pub schema: &'static str,
    pub status: &'static str,
    pub live_execution_supported: bool,
    pub config: PlanConfig,
    pub stages: Vec<Stage>,
    pub limitations: Vec<&'static str>,
}

#[cfg(test)]
mod tests {
    use super::*;

    pub fn config() -> PlanConfig {
        PlanConfig {
            schema: PLAN_SCHEMA.into(),
            project: Project::SpecMatrix,
            dataset: Dataset::CleverImproved,
            condition: "full".into(),
            seed: 2,
            task_ids: vec!["task-a".into(), "task-b".into()],
            max_feedback_rounds: 5,
            llm_concurrency: 8,
            lean_concurrency: 16,
        }
    }

    #[test]
    fn preserves_cohort_and_rejects_duplicates() {
        let mut value = config();
        value.validate().unwrap();
        value.task_ids.push("task-a".into());
        assert!(value.validate().is_err());
        value.task_ids.clear();
        assert!(value.validate().is_err());
    }

    #[test]
    fn rejects_legacy_schema_and_invalid_capacity() {
        for capacity in [0, 33, 128, 129] {
            let mut value = config();
            value.llm_concurrency = capacity;
            assert!(value.validate().is_err());
        }
        let mut value = config();
        value.schema = "python".into();
        assert!(value.validate().is_err());
        value = config();
        value.lean_concurrency = 17;
        assert!(value.validate().is_err());
    }

    #[test]
    fn public_input_rejects_private_fields() {
        let input = r#"{"id":"a","natural_language":"NL","signature":"sig","support_definitions":[],"reference":"secret"}"#;
        assert!(serde_json::from_str::<PublicTask>(input).is_err());
    }

    #[test]
    fn evidence_channels_and_unknown_are_distinct() {
        assert_ne!(EvidenceOutcome::Unknown, EvidenceOutcome::Refuted);
        assert_ne!(
            EvidenceOutcome::InfrastructureError,
            EvidenceOutcome::Refuted
        );
        assert_ne!(EvidenceKind::LlmJudgment, EvidenceKind::KernelProof);
        assert_ne!(EvidenceKind::NativeDecide, EvidenceKind::KernelProof);
    }
}

#[cfg(test)]
mod concurrency32_regression {
    #[test]
    fn typed_capacity_accepts_thirty_two_but_not_thirty_three() {
        assert_eq!(super::LLM_DEFAULT_CONCURRENCY, 32);
        assert!(super::typed::LlmConcurrency::new(32).is_ok());
        assert!(super::typed::LlmConcurrency::new(8).is_ok());
        assert!(super::typed::LlmConcurrency::new(33).is_err());
    }
}
