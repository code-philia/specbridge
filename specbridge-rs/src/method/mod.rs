//! SpecBridge planning compatibility and a backend-driven four-stage domain protocol.
//!
//! The Rust protocol is infrastructure, not a model implementation or a semantic proof.

pub mod domain;
pub mod model;
pub mod workflow;

use crate::types::Stage;

pub const CONDITIONS: &[&str] = &[
    "full",
    "direct",
    "no_reconstruction",
    "no_nlfp_refinement",
    "no_computable_feedback",
    "no_canonical_feedback",
];

pub fn stages(condition: &str) -> Vec<Stage> {
    let mut stages = vec![Stage::FreezeInputs, Stage::PrepareFixedEvaluation];
    if condition == "direct" {
        stages.push(Stage::DirectGeneration);
    } else {
        stages.extend([Stage::Train, Stage::Forward]);
    }
    stages.extend([
        Stage::PersistFinal,
        Stage::IndependentEvaluation,
        Stage::Metrics,
    ]);
    stages
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_has_no_training_and_evaluation_follows_persistence() {
        let plan = stages("direct");
        assert!(!plan.contains(&Stage::Train));
        assert!(!plan.contains(&Stage::Forward));
        let p = plan.iter().position(|s| *s == Stage::PersistFinal).unwrap();
        let e = plan
            .iter()
            .position(|s| *s == Stage::IndependentEvaluation)
            .unwrap();
        assert!(p < e);
        assert!(stages("full").contains(&Stage::Train));
    }
}
