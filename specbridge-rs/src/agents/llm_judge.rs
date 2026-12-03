//! One paper alignment judge for training feedback and held-out evaluation.
use super::{Agent, Contract, Tool, context::TaskInstanceInput, schema::DependencyContext};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stage {
    Training,
    IndependentEvaluation,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanComparison {
    pub candidate_specification: String,
    pub reference_specification: String,
    pub dependencies: DependencyContext,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub stage: Stage,
    pub task: TaskInstanceInput,
    pub lean: LeanComparison,
    pub canonical_program: Option<String>,
    pub instructions: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Output {
    pub equivalent: Option<bool>,
    pub explanation: String,
}

pub struct LlmJudge;
impl Agent for LlmJudge {
    const CONTRACT: Contract = Contract {
        name: "llm_judge",
        roles: &["training_alignment", "independent_judge"],
        prompts: &[
            "rust_bridge_experiment_protocol",
            "rust_bridge_intent_alignment",
        ],
        tools: &[Tool::Think],
    };
}
