//! Translate candidate Lean spec into an executable Python pre/post checker.
//! The canonical program belongs to the evaluator and is never model input.
use super::{Agent, Contract, Tool, context::TaskInstanceInput};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanInput {
    pub candidate_specification: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task: TaskInstanceInput,
    pub lean: LeanInput,
    pub instructions: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Output {
    pub source: String,
}

pub struct LeanSpecToPython;
impl Agent for LeanSpecToPython {
    const CONTRACT: Contract = Contract {
        name: "lean_spec_to_python",
        roles: &["python_checker"],
        prompts: &[
            "rust_bridge_experiment_protocol",
            "rust_bridge_python_checker",
        ],
        tools: &[Tool::Think],
    };
}
