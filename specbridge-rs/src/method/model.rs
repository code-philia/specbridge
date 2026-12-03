//! Asynchronous Rig Responses agent for every Rust-native SpecBridge model role.
use crate::agents::{
    self, Tool as AgentTool,
    tools::{
        AppendText, ListAvailableSkills, ReadSelectedSkill, ReadText, ReplaceText, SelectSkill,
        SkillSession, TextSession,
    },
};
use crate::runtime::llm::{LlmClient, ValidationFeedback};
use anyhow::{Context, Result, bail};
use rig_agent::prelude::*;
use rig_core::{
    completion::Effort,
    providers::openai::extension::{OpenAiOptions, ReasoningSummary},
    tool::{Tool, ToolContext, builtin::ThinkTool},
};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::future::Future;

const MAX_FORMAT_ATTEMPTS: usize = 4;
const MAX_AGENT_TURNS: usize = 12;

/// The only Lean capability available to the model's optional tools.
/// Production and test implementations can be supplied without coupling the
/// model client to an experiment runner.
pub trait LeanToolBackend: Clone + Send + Sync + 'static {
    fn safe_source(source: &str) -> Result<()>;
    fn check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> impl Future<Output = Result<LeanCheck>> + Send;
}

pub struct LeanCheck {
    pub ok: bool,
    pub diagnostic: String,
}

pub enum StageTools<R: LeanToolBackend> {
    None,
    PublicLean {
        runtime: R,
        support: Vec<String>,
    },
    ProofLean {
        runtime: R,
        support: Vec<String>,
        source: String,
        proposition: String,
    },
}

pub async fn ask_validated<T, F, R>(
    llm: &LlmClient,
    role: &str,
    system: &str,
    input: &Value,
    tools: StageTools<R>,
    mut validate: F,
) -> Result<T>
where
    T: DeserializeOwned,
    F: FnMut(&T) -> Result<()>,
    R: LeanToolBackend,
{
    let skill_session = SkillSession::from_request(role, input);
    let mut visible = input.clone();
    if skill_session.is_some() {
        redact_skill_bodies(&mut visible);
    }
    let request = serde_json::to_string(&visible)?;
    let contract = agents::contract(role).ok();
    let text_session = TextSession::from_request(role, input);
    let mut prior_failure: Option<String> = None;
    for attempt in 1..=MAX_FORMAT_ATTEMPTS {
        let mut preamble = match &prior_failure {
            None => system.to_owned(),
            Some(reason) => format!(
                "{system}\n\nPrevious response failed {reason}. Return exactly one complete JSON value matching response_schema. Keep the original task semantics."
            ),
        };
        if skill_session.is_some() {
            preamble.push_str("\n\nRelevant skills are optional. In this same invocation, use list_available_skills, then select_skill for each useful exact ID; read_selected_skill can inspect a selected skill again. Do not invent IDs or copy irrelevant skills.");
        }
        if text_session.is_some() {
            preamble.push_str("\n\nThis task edits existing text. Use read_current_text, replace_text or append_text, then read_current_text again. The final JSON text must equal your edited current text.");
        }
        let model = llm.rig_responses_client(role).completion(llm.model_id());
        let mut builder = AgentBuilder::new(model)
            .preamble(preamble)
            .reasoning(Effort::High)
            .provider_option(
                OpenAiOptions::new()
                    .store(false)
                    .reasoning_summary(ReasoningSummary::Auto),
            )
            .tool(ThinkTool)
            .default_max_turns(MAX_AGENT_TURNS);
        if contract.is_some_and(|c| c.tools.contains(&AgentTool::SelectSkill)) {
            if let Some(session) = &skill_session {
                builder = builder
                    .tool(ListAvailableSkills(session.clone()))
                    .tool(SelectSkill(session.clone()))
                    .tool(ReadSelectedSkill(session.clone()));
            }
        }
        if contract.is_some_and(|c| c.tools.contains(&AgentTool::ReplaceText)) {
            if let Some(session) = &text_session {
                builder = builder
                    .tool(ReadText(session.clone()))
                    .tool(ReplaceText(session.clone()))
                    .tool(AppendText(session.clone()));
            }
        }
        match &tools {
            StageTools::None => {}
            StageTools::PublicLean { runtime, support } => {
                builder = builder.tool(CheckPublicLean {
                    runtime: runtime.clone(),
                    support: support.clone(),
                })
            }
            StageTools::ProofLean {
                runtime,
                support,
                source,
                proposition,
            } => {
                builder = builder.tool(CheckExactProof {
                    runtime: runtime.clone(),
                    support: support.clone(),
                    source: source.clone(),
                    proposition: proposition.clone(),
                })
            }
        }
        let agent = builder.build();
        let result = agent
            .prompt(&request)
            .await
            .with_context(|| format!("Rig Responses agent failed for role {role}"))?;
        let output = result.output();
        let parsed = parse_json::<Value>(&output).and_then(|value| {
            if let Some(session) = &text_session {
                if session.edits() > 0 && !session.output_matches(role, &value) {
                    bail!("final response differs from the edited text workspace");
                }
            }
            if crate::agents::contract(role).is_ok() {
                crate::agents::validate_output(role, &value)?;
            }
            serde_json::from_value(value).context("model response does not match agent output")
        });
        match parsed {
            Ok(value) => {
                match validate(&value) {
                    Ok(()) => return Ok(value),
                    Err(error) => {
                        prior_failure = Some(match error.downcast_ref::<ValidationFeedback>() {
                        Some(feedback) => {
                            let (code, message) = feedback.recovery_message();
                            format!("{code}: {message}")
                        }
                        None => "caller_validation_failed: satisfy the original schema and constraints".into(),
                    });
                    }
                }
            }
            Err(_) => prior_failure = Some("JSON parsing".into()),
        }
        if attempt == MAX_FORMAT_ATTEMPTS {
            break;
        }
    }
    bail!(
        "Rig Responses agent exhausted {MAX_FORMAT_ATTEMPTS} format attempts for role {role}: {}",
        prior_failure.as_deref().unwrap_or("unknown format failure")
    )
}

fn redact_skill_bodies(value: &mut Value) {
    match value {
        Value::Object(map) => {
            if let Some(Value::Array(skills)) = map.get_mut("available_skills") {
                for skill in skills.iter_mut() {
                    if let Some(id) = skill.get("id").cloned() {
                        *skill = serde_json::json!({"id":id});
                    }
                }
            }
            for child in map.values_mut() {
                redact_skill_bodies(child);
            }
        }
        Value::Array(items) => {
            for child in items {
                redact_skill_bodies(child);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod skill_visibility_tests {
    use super::*;
    #[test]
    fn skill_content_is_only_available_through_tools() {
        let mut request = serde_json::json!({"input":{"context":{"prompt_bundle":{"available_skills":[{"id":"s1","content":"private skill guidance"}]}}}});
        redact_skill_bodies(&mut request);
        assert_eq!(
            request["input"]["context"]["prompt_bundle"]["available_skills"],
            serde_json::json!([{"id":"s1"}])
        );
        assert!(!request.to_string().contains("private skill guidance"));
    }
}

#[derive(Deserialize)]
struct ProofArgs {
    proof: String,
}

struct CheckExactProof<R: LeanToolBackend> {
    runtime: R,
    support: Vec<String>,
    source: String,
    proposition: String,
}

impl<R: LeanToolBackend> Tool for CheckExactProof<R> {
    const NAME: &'static str = "check_exact_lean_proof";
    type Args = ProofArgs;
    type Output = Value;
    type Error = std::io::Error;

    fn description(&self) -> String {
        "Check a proposed Lean by-term against the exact immutable proposition and source supplied for this proof role. Use the diagnostic to repair the proof; a failed check never changes the proposition.".into()
    }

    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"proof":{"type":"string","description":"Complete Lean by-term for the immutable proposition"}},"required":["proof"]})
    }

    async fn call(
        &self,
        _: &mut ToolContext,
        args: Self::Args,
    ) -> std::result::Result<Self::Output, Self::Error> {
        if args.proof.len() > 100_000 || !args.proof.trim_start().starts_with("by") {
            return Err(std::io::Error::other(
                "proof must be a bounded Lean by-term",
            ));
        }
        let suffix = format!(
            "theorem nlspec_rig_exact_proof : {} := {}\n#print axioms nlspec_rig_exact_proof",
            self.proposition, args.proof
        );
        let checked = self
            .runtime
            .check(&self.support, &self.source, &suffix, true)
            .await
            .map_err(|_| std::io::Error::other("exact Lean proof check failed"))?;
        Ok(
            json!({"ok":checked.ok,"diagnostic":checked.diagnostic.chars().take(8000).collect::<String>()}),
        )
    }
}

#[derive(Deserialize)]
struct LeanSourceArgs {
    source: String,
}

struct CheckPublicLean<R: LeanToolBackend> {
    runtime: R,
    support: Vec<String>,
}

impl<R: LeanToolBackend> Tool for CheckPublicLean<R> {
    const NAME: &'static str = "check_public_lean";
    type Args = LeanSourceArgs;
    type Output = Value;
    type Error = std::io::Error;

    fn description(&self) -> String {
        "Compile a proposed complete Lean problem_spec using only the public supporting definitions. Use this before returning a final source; a successful compilation does not prove semantic alignment.".into()
    }

    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"source":{"type":"string","description":"Complete proposed Lean specification source"}},"required":["source"]})
    }

    async fn call(
        &self,
        _: &mut ToolContext,
        args: Self::Args,
    ) -> std::result::Result<Self::Output, Self::Error> {
        if args.source.len() > 100_000 {
            return Err(std::io::Error::other("source too large"));
        }
        R::safe_source(&args.source)
            .map_err(|_| std::io::Error::other("source failed safety check"))?;
        let checked = self
            .runtime
            .check(&self.support, &args.source, "", false)
            .await
            .map_err(|_| std::io::Error::other("public Lean check failed"))?;
        Ok(
            json!({"ok":checked.ok,"diagnostic":checked.diagnostic.chars().take(8000).collect::<String>()}),
        )
    }
}

fn parse_json<T: DeserializeOwned>(output: &str) -> Result<T> {
    let trimmed = output.trim();
    let json = trimmed
        .strip_prefix("```json\n")
        .and_then(|rest| rest.strip_suffix("```"))
        .unwrap_or(trimmed)
        .trim();
    serde_json::from_str(json).context("model did not return a complete JSON value")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::circuit::Circuit;

    #[derive(Clone)]
    struct NoLean;
    impl LeanToolBackend for NoLean {
        fn safe_source(_: &str) -> Result<()> {
            Ok(())
        }
        async fn check(&self, _: &[String], _: &str, _: &str, _: bool) -> Result<LeanCheck> {
            anyhow::bail!("Lean is unavailable in this model-only test")
        }
    }

    #[test]
    fn complete_json_only() {
        assert_eq!(
            parse_json::<Value>("```json\n{\"ok\":true}\n```").unwrap()["ok"],
            true
        );
        assert!(parse_json::<Value>("some text {\"ok\":true}").is_err());
        assert!(parse_json::<Value>("{\"ok\":true} trailing").is_err());
    }

    #[tokio::test]
    #[ignore = "requires one real configured Responses API model call"]
    async fn configured_responses_api_smoke() -> Result<()> {
        let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .context("repository root")?;
        let output = std::env::temp_dir().join(format!(
            "nlspec-rig-responses-smoke-{}-{}",
            std::process::id(),
            crate::runtime::circuit::now_ms()
        ));
        tokio::fs::create_dir_all(&output).await?;
        let circuit = Circuit::open(&output, Default::default()).await?;
        let llm =
            LlmClient::from_environment_with_limit(repository, &output, "gpt-6-luna", circuit, 1)
                .await?;
        let answer: Value = ask_validated(
            &llm,
            "rig_responses_smoke",
            "Return only the requested JSON object. You may reason internally before answering.",
            &json!({"response_schema":"{\"ok\":true}","input":"Return ok=true"}),
            StageTools::<NoLean>::None,
            |value: &Value| {
                anyhow::ensure!(value["ok"] == true, "ok must be true");
                Ok(())
            },
        )
        .await?;
        assert_eq!(answer["ok"], true);
        assert!(llm.circuit().state().await?.settled >= 1);
        Ok(())
    }
}
