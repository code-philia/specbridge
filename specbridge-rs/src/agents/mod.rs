//! Paper-facing model roles, grouped by the actual method responsibilities.
//! The controller owns workflow order, while each agent owns its request/response
//! contract and model-callable capabilities.

pub mod context;
pub mod lean_prover;
pub mod lean_spec_to_python;
pub mod llm_judge;
pub mod nlfp_decoder;
pub mod nlfp_encoder;
pub mod nlfp_generator;
pub mod prompt_refinement;
pub mod schema;
pub mod test_input_generator;
pub mod tools;

use anyhow::{Context, Result, bail, ensure};
use serde::de::DeserializeOwned;
use serde_json::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    Think,
    ReadSkills,
    SelectSkill,
    CheckPublicLean,
    CheckExactLeanProof,
    ReadText,
    ReplaceText,
    AppendText,
}

#[derive(Clone, Copy, Debug)]
pub struct Contract {
    pub name: &'static str,
    pub roles: &'static [&'static str],
    pub prompts: &'static [&'static str],
    pub tools: &'static [Tool],
}

pub trait Agent {
    const CONTRACT: Contract;
}

pub const ALL: &[Contract] = &[
    nlfp_encoder::NlfpEncoder::CONTRACT,
    nlfp_generator::NlfpGenerator::CONTRACT,
    nlfp_decoder::NlfpDecoder::CONTRACT,
    test_input_generator::TestInputGenerator::CONTRACT,
    lean_spec_to_python::LeanSpecToPython::CONTRACT,
    lean_prover::LeanProver::CONTRACT,
    llm_judge::LlmJudge::CONTRACT,
    prompt_refinement::PromptRefinement::CONTRACT,
];

pub fn contract(role: &str) -> Result<&'static Contract> {
    ALL.iter()
        .find(|agent| agent.roles.contains(&role))
        .ok_or_else(|| anyhow::anyhow!("unregistered SpecBridge model role: {role}"))
}

pub fn require_tool(role: &str, tool: Tool) -> Result<()> {
    if contract(role)?.tools.contains(&tool) {
        Ok(())
    } else {
        bail!("agent role {role} is not allowed to call {tool:?}")
    }
}

fn decode<T: DeserializeOwned>(role: &str, data: &Value, kind: &str) -> Result<()> {
    serde_json::from_value::<T>(data.clone())
        .map(|_| ())
        .with_context(|| format!("invalid {role} agent {kind}"))
}

fn validate_decoder_input(role: &str, data: &Value) -> Result<()> {
    let input: nlfp_decoder::Input = serde_json::from_value(data.clone())
        .with_context(|| format!("invalid {role} decoder input"))?;
    match (role, input.action) {
        ("candidate", nlfp_decoder::Action::Generate) => {
            ensure!(
                input.lean.previous_source.is_none() && input.lean.compiler_diagnostic.is_none(),
                "initial decoder request must not carry repair evidence"
            );
        }
        ("repair", nlfp_decoder::Action::CompileRepair) => {
            ensure!(
                input
                    .lean
                    .previous_source
                    .as_ref()
                    .is_some_and(|s| !s.trim().is_empty())
                    && input
                        .lean
                        .compiler_diagnostic
                        .as_ref()
                        .is_some_and(|s| !s.trim().is_empty()),
                "decoder repair requires source and actual compiler diagnostic"
            );
        }
        _ => bail!("decoder action does not match the requested stage"),
    }
    Ok(())
}

fn validate_test_input(role: &str, data: &Value) -> Result<()> {
    let input: test_input_generator::Input = serde_json::from_value(data.clone())
        .with_context(|| format!("invalid {role} test input"))?;
    ensure!(
        input.task.type_desc.is_some(),
        "test input generator requires task type"
    );
    match (role, input.context) {
        ("test_generation", test_input_generator::ProposalContext::Training { .. })
        | ("fixed_test_generation", test_input_generator::ProposalContext::Fixed { .. }) => Ok(()),
        _ => bail!("test input context does not match requested stage"),
    }
}

pub fn validate_input(role: &str, data: &Value) -> Result<()> {
    match role {
        "reconstruction" => decode::<nlfp_encoder::Input>(role, data, "input"),
        "encode" => decode::<nlfp_generator::Input>(role, data, "input"),
        "candidate" | "repair" => validate_decoder_input(role, data),
        "test_generation" | "fixed_test_generation" => validate_test_input(role, data),
        "python_checker" => decode::<lean_spec_to_python::Input>(role, data, "input"),
        "proof" => decode::<lean_prover::Input>(role, data, "input"),
        "training_alignment" | "independent_judge" => {
            decode::<llm_judge::Input>(role, data, "input")
        }
        "aggregate" => decode::<prompt_refinement::Input>(role, data, "input"),
        _ => bail!("unregistered SpecBridge model role: {role}"),
    }
}

pub fn validate_output(role: &str, data: &Value) -> Result<()> {
    match role {
        "reconstruction" => decode::<nlfp_encoder::Output>(role, data, "output"),
        "encode" => decode::<nlfp_generator::Output>(role, data, "output"),
        "candidate" => decode::<nlfp_decoder::Output>(role, data, "output"),
        "repair" => decode::<nlfp_decoder::Output>(role, data, "output"),
        "test_generation" | "fixed_test_generation" => {
            decode::<test_input_generator::Output>(role, data, "output")
        }
        "python_checker" => decode::<lean_spec_to_python::Output>(role, data, "output"),
        "proof" => decode::<lean_prover::Output>(role, data, "output"),
        "training_alignment" | "independent_judge" => {
            decode::<llm_judge::Output>(role, data, "output")
        }
        "aggregate" => decode::<prompt_refinement::Output>(role, data, "output"),
        _ => bail!("unregistered SpecBridge model role: {role}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{collections::BTreeSet, path::Path};
    #[test]
    fn paper_agents_have_unique_modes_and_packaged_prompts() {
        let library = crate::bridge::common::PromptLibrary::new(Path::new("."));
        let mut names = BTreeSet::new();
        let mut roles = BTreeSet::new();
        for agent in ALL {
            assert!(names.insert(agent.name));
            assert!(agent.tools.contains(&Tool::Think));
            for role in agent.roles {
                assert!(roles.insert(role));
            }
            for prompt in agent.prompts {
                assert!(!library.load(prompt).unwrap().trim().is_empty());
            }
        }
        assert_eq!(ALL.len(), 8);
        assert_eq!(roles.len(), 11);
        assert!(contract("skill_selection").is_err());
        assert!(require_tool("independent_judge", Tool::CheckPublicLean).is_err());
        assert!(require_tool("candidate", Tool::SelectSkill).is_ok());
        assert!(require_tool("proof", Tool::CheckExactLeanProof).is_ok());
    }

    #[test]
    fn decoder_request_rejects_hashes_and_requires_real_repair_context() {
        use crate::method::{
            domain::{NonEmpty, PublicTask},
            workflow::Prompts,
        };
        let task = PublicTask::new(
            "x",
            "return the input",
            "implementation : Nat → Nat",
            vec![],
        )
        .unwrap();
        let prompt = NonEmpty::new("prompt").unwrap();
        let prompts = Prompts {
            encoder: prompt.clone(),
            generator: prompt.clone(),
            decoder: prompt,
        };
        let artifact = serde_json::json!({"expected_declaration":"problem_spec","artifact_kind":"specification","result_sort":"Prop","implementation_role":"parameter","quantification":"point","public_signature":"implementation : Nat → Nat","public_signature_role":"signature","requires_top_level_implementation":true,"input_scope":"task","output_obligation_review":[]});
        let mut request = serde_json::json!({"action":"generate","task":{"public":task},
            "prompt_bundle":{"prompts":prompts,"available_skills":[],"selection_limit":0},
            "plan":{"nlfp":"return input","format":"NLFP"},
            "lean":{"previous_source":null,"compiler_diagnostic":null},
            "constraints":{"artifact":artifact,"public_support":[]}});
        validate_input("candidate", &request).unwrap();
        request["context_sha256"] = serde_json::json!("a".repeat(64));
        assert!(validate_input("candidate", &request).is_err());
        request.as_object_mut().unwrap().remove("context_sha256");
        request["action"] = serde_json::json!("compile_repair");
        assert!(validate_input("repair", &request).is_err());
        request["lean"]["previous_source"] = serde_json::json!("def problem_spec := True");
        request["lean"]["compiler_diagnostic"] = serde_json::json!("unknown identifier");
        validate_input("repair", &request).unwrap();
        assert!(validate_input("candidate", &request).is_err());
    }
}
