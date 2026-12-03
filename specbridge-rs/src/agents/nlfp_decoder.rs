//! Shared paper decoder D. The same agent renders NLFP to Lean and repairs
//! compiler errors. Hashes, cache keys and audit receipts stay in Rust.
use super::{
    Agent, Contract, Tool,
    context::{PlanInput, PromptBundleInput, TaskInstanceInput},
    schema::ArtifactContract,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Action {
    Generate,
    CompileRepair,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanInput {
    pub previous_source: Option<String>,
    pub compiler_diagnostic: Option<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanConstraints {
    pub artifact: ArtifactContract,
    pub public_support: Vec<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub action: Action,
    pub task: TaskInstanceInput,
    pub prompt_bundle: PromptBundleInput,
    pub plan: PlanInput,
    pub lean: LeanInput,
    pub constraints: LeanConstraints,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    pub source: String,
}

pub struct NlfpDecoder;
impl Agent for NlfpDecoder {
    const CONTRACT: Contract = Contract {
        name: "nlfp_decoder",
        roles: &["candidate", "repair"],
        prompts: &["rust_bridge_experiment_protocol", "rust_nlfp_advisory"],
        tools: &[
            Tool::Think,
            Tool::ReadSkills,
            Tool::SelectSkill,
            Tool::ReadText,
            Tool::ReplaceText,
            Tool::AppendText,
            Tool::CheckPublicLean,
        ],
    };
}
