//! Bounded ReAct tools for per-call skill choice and text editing.
use rig_core::tool::{Tool, ToolContext};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    sync::{Arc, Mutex},
};

fn error(message: impl Into<String>) -> io::Error {
    io::Error::other(message.into())
}

fn payload(request: &Value) -> &Value {
    let data = &request["input"];
    data.get("context").unwrap_or(data)
}

#[derive(Clone)]
pub struct SkillSession {
    skills: Arc<BTreeMap<String, String>>,
    selected: Arc<Mutex<BTreeSet<String>>>,
    limit: usize,
}

impl SkillSession {
    pub fn from_request(role: &str, request: &Value) -> Option<Self> {
        let data = payload(request);
        let skills = match role {
            "encode" | "candidate" | "repair" => &data["prompt_bundle"]["available_skills"],
            _ => return None,
        }
        .as_array()?;
        if skills.is_empty() {
            return None;
        }
        let entries = skills
            .iter()
            .map(|skill| {
                Some((
                    skill["id"].as_str()?.to_owned(),
                    skill["content"].as_str()?.to_owned(),
                ))
            })
            .collect::<Option<BTreeMap<_, _>>>()?;
        let limit = data["prompt_bundle"]["selection_limit"]
            .as_u64()
            .unwrap_or(5)
            .min(32) as usize;
        Some(Self {
            skills: Arc::new(entries),
            selected: Arc::new(Mutex::new(BTreeSet::new())),
            limit,
        })
    }
    pub fn selected(&self) -> Vec<String> {
        self.selected
            .lock()
            .expect("skill selection mutex poisoned")
            .iter()
            .cloned()
            .collect()
    }
}

#[derive(Clone)]
pub struct ListAvailableSkills(pub SkillSession);
#[derive(Deserialize)]
pub struct EmptyArgs {}
impl Tool for ListAvailableSkills {
    const NAME: &'static str = "list_available_skills";
    type Args = EmptyArgs;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "List available skill IDs. Select only useful IDs inside this same agent call.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{},"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, _: Self::Args) -> Result<Value, io::Error> {
        Ok(
            json!({"ids":self.0.skills.keys().collect::<Vec<_>>(),"limit":self.0.limit,"selected":self.0.selected()}),
        )
    }
}

#[derive(Clone)]
pub struct SelectSkill(pub SkillSession);
#[derive(Deserialize)]
pub struct SkillId {
    pub id: String,
}
impl Tool for SelectSkill {
    const NAME: &'static str = "select_skill";
    type Args = SkillId;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "Select one exact available skill ID and read its content for this agent invocation; the bounded choice is recorded in this call.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"id":{"type":"string"}},"required":["id"],"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, args: Self::Args) -> Result<Value, io::Error> {
        let content = self
            .0
            .skills
            .get(&args.id)
            .ok_or_else(|| error("unknown skill ID"))?;
        let mut selected = self
            .0
            .selected
            .lock()
            .map_err(|_| error("skill state unavailable"))?;
        if !selected.contains(&args.id) && selected.len() >= self.0.limit {
            return Err(error("skill selection limit reached"));
        }
        selected.insert(args.id.clone());
        Ok(json!({"id":args.id,"content":content,"selected":selected.iter().collect::<Vec<_>>()}))
    }
}

#[derive(Clone)]
pub struct ReadSelectedSkill(pub SkillSession);
impl Tool for ReadSelectedSkill {
    const NAME: &'static str = "read_selected_skill";
    type Args = SkillId;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "Read the current content of a skill already selected in this invocation.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"id":{"type":"string"}},"required":["id"],"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, args: Self::Args) -> Result<Value, io::Error> {
        if !self
            .0
            .selected
            .lock()
            .map_err(|_| error("skill state unavailable"))?
            .contains(&args.id)
        {
            return Err(error("skill was not selected"));
        }
        Ok(
            json!({"id":args.id,"content":self.0.skills.get(&args.id).ok_or_else(||error("unknown skill ID"))?}),
        )
    }
}

#[derive(Clone)]
pub struct TextSession {
    texts: Arc<Mutex<BTreeMap<String, String>>>,
    edits: Arc<Mutex<usize>>,
    max_chars: usize,
}
impl TextSession {
    pub fn from_request(role: &str, request: &Value) -> Option<Self> {
        let data = payload(request);
        let (texts, max_chars) = match role {
            "repair" => {
                let source = data["lean"]["previous_source"].as_str()?.to_owned();
                (BTreeMap::from([("lean_source".into(), source)]), 100_000)
            }
            "aggregate" => {
                let prompts = &data["prompts"];
                (
                    BTreeMap::from([
                        ("encoder".into(), prompts["encoder"].as_str()?.to_owned()),
                        (
                            "generator".into(),
                            prompts["generator"].as_str()?.to_owned(),
                        ),
                        ("decoder".into(), prompts["decoder"].as_str()?.to_owned()),
                    ]),
                    6_000,
                )
            }
            _ => return None,
        };
        Some(Self {
            texts: Arc::new(Mutex::new(texts)),
            edits: Arc::new(Mutex::new(0)),
            max_chars,
        })
    }
    pub fn snapshot(&self) -> BTreeMap<String, String> {
        self.texts.lock().expect("text state poisoned").clone()
    }
    pub fn edits(&self) -> usize {
        *self.edits.lock().expect("edit count poisoned")
    }
    fn update(&self, target: &str, old: Option<&str>, new: &str) -> Result<String, io::Error> {
        let mut texts = self
            .texts
            .lock()
            .map_err(|_| error("text state unavailable"))?;
        let current = texts
            .get(target)
            .ok_or_else(|| error("unknown text target"))?
            .clone();
        let next = match old {
            Some(old) => {
                if old.is_empty() || current.matches(old).count() != 1 {
                    return Err(error("old text must match exactly once"));
                }
                current.replacen(old, new, 1)
            }
            None => format!("{current}{new}"),
        };
        if next.chars().count() > self.max_chars {
            return Err(error("edited text exceeds limit"));
        }
        texts.insert(target.into(), next.clone());
        *self
            .edits
            .lock()
            .map_err(|_| error("edit count unavailable"))? += 1;
        Ok(next)
    }
    pub fn output_matches(&self, role: &str, value: &Value) -> bool {
        let texts = self.snapshot();
        match role {
            "repair" => value["source"].as_str() == texts.get("lean_source").map(String::as_str),
            "aggregate" => ["encoder", "generator", "decoder"]
                .iter()
                .all(|key| value["prompts"][key].as_str() == texts.get(*key).map(String::as_str)),
            _ => true,
        }
    }
}

#[derive(Clone)]
pub struct ReadText(pub TextSession);
#[derive(Deserialize)]
pub struct Target {
    pub target: String,
}
impl Tool for ReadText {
    const NAME: &'static str = "read_current_text";
    type Args = Target;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "Read the current editable Lean source or encoder/generator/decoder prompt.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"target":{"type":"string"}},"required":["target"],"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, args: Self::Args) -> Result<Value, io::Error> {
        let texts = self
            .0
            .texts
            .lock()
            .map_err(|_| error("text state unavailable"))?;
        Ok(
            json!({"target":args.target,"text":texts.get(&args.target).ok_or_else(||error("unknown text target"))?}),
        )
    }
}

#[derive(Clone)]
pub struct ReplaceText(pub TextSession);
#[derive(Deserialize)]
pub struct ReplaceArgs {
    pub target: String,
    pub old: String,
    pub new: String,
}
impl Tool for ReplaceText {
    const NAME: &'static str = "replace_text";
    type Args = ReplaceArgs;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "Replace one exact occurrence in the current editable text. Read the text first; replacement is rejected if the old text is absent or ambiguous.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"target":{"type":"string"},"old":{"type":"string"},"new":{"type":"string"}},"required":["target","old","new"],"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, args: Self::Args) -> Result<Value, io::Error> {
        let text = self.0.update(&args.target, Some(&args.old), &args.new)?;
        Ok(json!({"target":args.target,"text":text,"edits":self.0.edits()}))
    }
}

#[derive(Clone)]
pub struct AppendText(pub TextSession);
#[derive(Deserialize)]
pub struct AppendArgs {
    pub target: String,
    pub text: String,
}
impl Tool for AppendText {
    const NAME: &'static str = "append_text";
    type Args = AppendArgs;
    type Output = Value;
    type Error = io::Error;
    fn description(&self) -> String {
        "Append bounded text to the current editable Lean source or prompt; read it again to inspect the result.".into()
    }
    fn parameters(&self) -> Value {
        json!({"type":"object","properties":{"target":{"type":"string"},"text":{"type":"string"}},"required":["target","text"],"additionalProperties":false})
    }
    async fn call(&self, _: &mut ToolContext, args: Self::Args) -> Result<Value, io::Error> {
        let text = self.0.update(&args.target, None, &args.text)?;
        Ok(json!({"target":args.target,"text":text,"edits":self.0.edits()}))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_replacement_and_role_output_binding() {
        let request =
            json!({"input":{"context":{"lean":{"previous_source":"def problem_spec := True"}}}});
        let session = TextSession::from_request("repair", &request).unwrap();
        assert!(session.update("lean_source", Some("True"), "False").is_ok());
        assert!(
            session
                .update("lean_source", Some("True"), "False")
                .is_err()
        );
        assert!(session.output_matches("repair", &json!({"source":"def problem_spec := False"})));
        assert!(!session.output_matches("repair", &json!({"source":"def problem_spec := True"})));
    }
    #[test]
    fn skill_ids_are_bounded_and_exact() {
        let request = json!({"input":{"context":{"prompt_bundle":{"available_skills":[{"id":"s1","content":"one"},{"id":"s2","content":"two"}],"selection_limit":1}}}});
        let session = SkillSession::from_request("encode", &request).unwrap();
        assert_eq!(session.limit, 1);
        assert!(session.skills.contains_key("s1"));
        assert!(!session.skills.contains_key("missing"));
    }
}
