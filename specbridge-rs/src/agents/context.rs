//! Shared, explicit boundaries between public task data, prompts, Lean work,
//! private training evidence, and experiment-only test inputs.
use crate::{
    interop::TypeDesc,
    method::{
        domain::PublicTask,
        workflow::{Prompts, Skill},
    },
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaskInstanceInput {
    pub public: PublicTask,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_desc: Option<TypeDesc>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PromptBundleInput {
    pub prompts: Prompts,
    #[serde(default)]
    pub available_skills: Vec<Skill>,
    #[serde(default)]
    pub selection_limit: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanInput {
    pub nlfp: String,
    pub format: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InputCounts {
    pub positive: usize,
    pub negative: usize,
}
