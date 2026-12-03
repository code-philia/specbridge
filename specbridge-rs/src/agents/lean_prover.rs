//! Model-assisted proof search for the exact fixed Lean point obligation.
use super::{Agent, Contract, Tool, schema::DependencyContext};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanGoal {
    pub support: Vec<String>,
    pub source: String,
    pub proposition: String,
    pub dependencies: DependencyContext,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProofAttempt {
    pub guidance: Option<String>,
    pub diagnostic: String,
    pub attempt: usize,
    pub max_attempts: usize,
    pub previous_diagnostic: Option<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub goal: LeanGoal,
    pub attempt: ProofAttempt,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    pub proof: String,
}

pub struct LeanProver;
impl Agent for LeanProver {
    const CONTRACT: Contract = Contract {
        name: "lean_prover",
        roles: &["proof"],
        prompts: &[
            "rust_bridge_experiment_protocol",
            "rust_concrete_testcase_proof",
        ],
        tools: &[Tool::Think, Tool::CheckExactLeanProof],
    };
}
