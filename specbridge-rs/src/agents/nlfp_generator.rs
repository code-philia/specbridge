//! G: encode public natural-language requirements and signature into NLFP.
use super::{
    Agent, Contract, Tool,
    context::{PromptBundleInput, TaskInstanceInput},
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task: TaskInstanceInput,
    pub prompt_bundle: PromptBundleInput,
    pub nlfp_format: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Output {
    pub text: String,
}

pub struct NlfpGenerator;
impl Agent for NlfpGenerator {
    const CONTRACT: Contract = Contract {
        name: "nlfp_generator",
        roles: &["encode"],
        prompts: &["rust_bridge_experiment_protocol", "rust_nlfp_advisory"],
        tools: &[Tool::Think, Tool::ReadSkills, Tool::SelectSkill],
    };
}
