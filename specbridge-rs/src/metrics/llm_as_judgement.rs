//! LLM-as-judge metric contract.
//!
//! This metric is a heuristic judgment of candidate intent alignment. It is
//! never Lean proof evidence and `equivalent = null` remains UNKNOWN.
use crate::agents::context::TaskInstanceInput;
use crate::agents::schema::DependencyContext;
use crate::method::domain::NonEmpty;
use crate::method::workflow::Evidence;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    Training,
    IndependentEvaluation,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Input {
    pub stage: Stage,
    pub task: TaskInstanceInput,
    pub candidate_specification: String,
    pub reference_specification: String,
    pub dependencies: DependencyContext,
    pub canonical_program: Option<String>,
    pub instructions: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    /// `Some(true)` = aligned, `Some(false)` = misaligned, `None` = UNKNOWN.
    pub equivalent: Option<bool>,
    pub explanation: String,
}

impl Output {
    pub fn validate(&self) -> anyhow::Result<()> {
        anyhow::ensure!(
            !self.explanation.trim().is_empty(),
            "judge explanation is empty"
        );
        anyhow::ensure!(
            self.explanation.len() <= 16 * 1024,
            "judge explanation is too large"
        );
        Ok(())
    }

    pub fn into_evidence(self) -> Evidence {
        let explanation =
            NonEmpty::new(self.explanation).expect("validated LLM judge explanation is non-empty");
        match self.equivalent {
            Some(true) => Evidence::Pass {
                receipt: NonEmpty::new("llm_as_judgement/v1".to_owned()).unwrap(),
                evidence: explanation,
            },
            Some(false) => Evidence::Fail {
                receipt: NonEmpty::new("llm_as_judgement/v1".to_owned()).unwrap(),
                evidence: explanation,
            },
            None => Evidence::Unknown {
                reason: explanation,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn output_is_explicit_about_unknown() {
        let output: Output = serde_json::from_value(serde_json::json!({
            "equivalent": null,
            "explanation": "public wording leaves the boundary unresolved"
        }))
        .unwrap();
        assert!(matches!(output.into_evidence(), Evidence::Unknown { .. }));
    }
}
