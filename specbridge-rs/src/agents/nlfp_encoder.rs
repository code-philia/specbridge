//! E: encode a training task's reference Lean specification into NLFP.
use super::{
    Agent, Contract, Tool,
    context::{PromptBundleInput, TaskInstanceInput},
    schema::DependencyContext,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TrainingLeanInput {
    pub reference_specification: String,
    pub dependencies: DependencyContext,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task: TaskInstanceInput,
    pub prompt_bundle: PromptBundleInput,
    pub lean: TrainingLeanInput,
    pub nlfp_format: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Output {
    pub text: String,
}

pub struct NlfpEncoder;
impl Agent for NlfpEncoder {
    const CONTRACT: Contract = Contract {
        name: "nlfp_encoder",
        roles: &["reconstruction"],
        prompts: &["rust_bridge_experiment_protocol", "rust_nlfp_advisory"],
        tools: &[Tool::Think],
    };
}
