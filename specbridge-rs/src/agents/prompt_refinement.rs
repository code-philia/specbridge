//! One reflection call after both frozen training paths complete.
//! Machine receipts and hashes never enter the model-facing report.
use super::{Agent, Contract, Tool};
use crate::method::workflow::{Budgets, Evidence, Phase, Prompts, TrainingRecord};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Signal {
    pub status: String,
    pub detail: Option<String>,
}
impl Signal {
    fn from_evidence(value: Option<&Evidence>, include_detail: bool) -> Self {
        let (status, detail) = match value {
            Some(Evidence::Pass { evidence, .. }) => ("pass", Some(evidence.as_str())),
            Some(Evidence::Fail { evidence, .. }) => ("fail", Some(evidence.as_str())),
            Some(Evidence::Unknown { reason }) => ("unknown", Some(reason.as_str())),
            Some(Evidence::InfrastructureError { reason }) => {
                ("infrastructure_error", Some(reason.as_str()))
            }
            Some(Evidence::Missing { reason }) => ("missing", Some(reason.as_str())),
            Some(Evidence::NotAttempted { reason }) => ("not_attempted", Some(reason.as_str())),
            None => ("not_attempted", None),
        };
        Self {
            status: status.to_owned(),
            detail: if include_detail {
                detail.map(redact_machine_tokens)
            } else {
                None
            },
        }
    }
}
fn redact_machine_tokens(value: &str) -> String {
    value
        .split_whitespace()
        .take(350)
        .map(|word| {
            if word.contains("/tmp/") || word.contains("runs/") || word.contains("physical-calls/")
            {
                return "<machine-path>".to_owned();
            }
            let mut result = String::new();
            let chars = word.chars().collect::<Vec<_>>();
            let mut index = 0;
            while index < chars.len() {
                let mut end = index;
                while end < chars.len() && chars[end].is_ascii_hexdigit() {
                    end += 1;
                }
                if end - index >= 32 {
                    result.push_str("<machine-id>");
                    index = end;
                } else {
                    result.push(chars[index]);
                    index += 1;
                }
            }
            result
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TrainingObservation {
    pub task_id: String,
    pub path: Phase,
    pub nlfp: Option<String>,
    pub lean_specification: Option<String>,
    pub alignment: Signal,
    pub compilation: Signal,
    pub computable: Signal,
    pub canonical: Signal,
    pub error: Option<String>,
}
impl TrainingObservation {
    fn from_record(record: &TrainingRecord, path: Phase) -> Self {
        let feedback = record.feedback.as_ref();
        Self {
            task_id: record.task_id.clone(),
            path,
            nlfp: record
                .candidate
                .as_ref()
                .map(|c| c.nlfp.as_str().to_owned()),
            lean_specification: record
                .candidate
                .as_ref()
                .map(|c| c.spec.as_str().to_owned()),
            alignment: Signal::from_evidence(feedback.map(|f| &f.alignment), true),
            compilation: Signal::from_evidence(feedback.map(|f| &f.compilation), true),
            computable: Signal::from_evidence(feedback.and_then(|f| f.computable.as_ref()), true),
            canonical: Signal::from_evidence(feedback.and_then(|f| f.canonical.as_ref()), true),
            error: record
                .error
                .as_ref()
                .map(|e| redact_machine_tokens(e.as_str())),
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RoundFeedback {
    pub paper_full_round: bool,
    pub observations: Vec<TrainingObservation>,
    pub budgets: Budgets,
    pub contract: String,
}
impl RoundFeedback {
    pub fn from_records(
        records: &[TrainingRecord],
        paper_full_round: bool,
        phase: Phase,
        budgets: &Budgets,
        contract: String,
    ) -> Self {
        let split = if paper_full_round {
            records.len() / 2
        } else {
            records.len()
        };
        let observations = records
            .iter()
            .enumerate()
            .map(|(index, record)| {
                let path = if paper_full_round {
                    if index < split {
                        Phase::Reconstruction
                    } else {
                        Phase::Library
                    }
                } else {
                    phase
                };
                TrainingObservation::from_record(record, path)
            })
            .collect();
        Self {
            paper_full_round,
            observations,
            budgets: budgets.clone(),
            contract,
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub prompts: Prompts,
    pub feedback: RoundFeedback,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Output {
    pub prompts: Prompts,
}

pub struct PromptRefinement;
impl Agent for PromptRefinement {
    const CONTRACT: Contract = Contract {
        name: "prompt_refinement",
        roles: &["aggregate"],
        prompts: &["rust_bridge_experiment_protocol", "rust_bridge_aggregate"],
        tools: &[
            Tool::Think,
            Tool::ReadText,
            Tool::ReplaceText,
            Tool::AppendText,
        ],
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::method::domain::NonEmpty;
    #[test]
    fn feedback_projection_excludes_receipts_and_hashes() {
        let hash = "a".repeat(64);
        let signal = Signal::from_evidence(
            Some(&Evidence::Fail {
                receipt: NonEmpty::new(format!("/tmp/{hash}/receipt.json")).unwrap(),
                evidence: NonEmpty::new(format!("Lean error {hash} at /tmp/source.lean")).unwrap(),
            }),
            true,
        );
        let encoded = serde_json::to_string(&signal).unwrap();
        assert!(!encoded.contains(&hash));
        assert!(!encoded.contains("receipt.json"));
        assert!(!encoded.contains("/tmp/source.lean"));
        assert!(encoded.contains("Lean error"));
    }
}
