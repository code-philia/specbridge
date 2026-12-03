//! Experiment data preparation: propose typed arguments only.
//! Python computes the correct output; Rust mutates it deterministically.
use super::{
    Agent, Contract, Tool,
    context::{InputCounts, TaskInstanceInput},
    schema::DependencyContext,
};
use crate::method::workflow::Candidate;
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", content = "data", rename_all = "snake_case")]
pub enum ProposalContext {
    Training {
        candidate: Candidate,
    },
    Fixed {
        reference_specification: String,
        dependencies: DependencyContext,
        attempt: usize,
        previous_preparation: PreparationFeedback,
    },
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparationFeedback {
    pub rejected: Vec<RejectedInput>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RejectedInput {
    pub positive: bool,
    pub arguments: Vec<Value>,
    pub reference_status: String,
}
impl PreparationFeedback {
    pub fn from_machine_record(record: &Value) -> Self {
        let rejected = record["rejected_proposals"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|entry| {
                Some(RejectedInput {
                    positive: entry["proposed_positive"].as_bool()?,
                    arguments: entry["point"]["arguments"].as_array()?.clone(),
                    reference_status: entry["reference_evidence"]["status"]
                        .as_str()
                        .unwrap_or("unknown")
                        .to_owned(),
                })
            })
            .collect();
        Self { rejected }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task: TaskInstanceInput,
    pub counts: InputCounts,
    pub context: ProposalContext,
    pub instructions: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    pub positive_inputs: Vec<Vec<Value>>,
    pub negative_inputs: Vec<Vec<Value>>,
}

pub struct TestInputGenerator;
impl Agent for TestInputGenerator {
    const CONTRACT: Contract = Contract {
        name: "test_input_generator",
        roles: &["test_generation", "fixed_test_generation"],
        prompts: &[
            "rust_bridge_experiment_protocol",
            "rust_bridge_test_proposals",
        ],
        tools: &[Tool::Think],
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovery_projection_keeps_inputs_without_machine_receipts() {
        let record = serde_json::json!({
            "diagnostic_artifact": "/tmp/private/receipt.json",
            "rejected_proposals": [{
                "proposed_positive": false,
                "point": {"arguments": [1], "output": 2},
                "reference_evidence": {"status": "unknown", "receipt": "/tmp/private/receipt.json"},
                "point_audit_receipt": "/tmp/private/receipt.json"
            }]
        });
        let projected =
            serde_json::to_string(&PreparationFeedback::from_machine_record(&record)).unwrap();
        assert!(projected.contains("\"arguments\":[1]"));
        assert!(!projected.contains("receipt"));
        assert!(!projected.contains("/tmp/"));
        assert!(!projected.contains("\"output\""));
    }
}
