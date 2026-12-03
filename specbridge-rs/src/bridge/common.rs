use crate::agents::{self, Tool};
use crate::interop::TypeDesc;
use crate::runtime::{
    circuit::atomic_json,
    gate::MachineGate,
    llm::{LlmClient, ValidationFeedback},
    process::{ProcessLimits, ProcessOutcome, ProcessSpec, spawn_admitted},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

pub const PROMPTS: &[(&str, &str)] = &[
    ("rust_bridge_experiment_protocol", "shared/protocol.md"),
    ("rust_bridge_guidance", "generation/decoder_guidance.md"),
    ("rust_bridge_experiment_manual", "generation/manual.md"),
    ("rust_nlfp_advisory", "generation/nlfp.md"),
    (
        "rust_bridge_experiment_review",
        "review/experiment_review.md",
    ),
    ("rust_bridge_test_proposals", "tests/proposals.md"),
    ("rust_bridge_intent_alignment", "judge/alignment.md"),
    ("rust_bridge_python_checker", "judge/python_checker.md"),
    ("rust_bridge_aggregate", "learning/aggregate.md"),
    ("rust_concrete_testcase_proof", "proof/concrete_point.md"),
];

pub struct PromptLibrary {
    root: PathBuf,
}
impl PromptLibrary {
    pub fn new(_repository: &Path) -> Self {
        Self {
            root: PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("prompts"),
        }
    }
    pub fn path(&self, name: &str) -> Result<PathBuf> {
        let relative = PROMPTS
            .iter()
            .find(|(id, _)| *id == name)
            .map(|(_, path)| *path)
            .with_context(|| format!("unknown prompt: {name}"))?;
        Ok(self.root.join(relative))
    }
    pub fn load(&self, name: &str) -> Result<String> {
        Ok(std::fs::read_to_string(self.path(name)?)?)
    }
}

#[cfg(test)]
mod local_prompt_tests {
    use super::{PROMPTS, PromptLibrary, ensure_declared_tools_bound};
    use serde_json::json;
    use std::path::Path;

    #[test]
    fn prompt_library_reads_the_packaged_copy() {
        let prompt = PromptLibrary::new(Path::new("/unrelated-data-root"))
            .load("rust_bridge_experiment_protocol")
            .unwrap();
        assert!(!prompt.trim().is_empty());
    }

    #[test]
    fn every_packaged_prompt_is_registered_and_used() {
        let library = PromptLibrary::new(Path::new("/unrelated-data-root"));
        let mut actual = Vec::new();
        for group in std::fs::read_dir(&library.root).unwrap() {
            for file in std::fs::read_dir(group.unwrap().path()).unwrap() {
                actual.push(file.unwrap().path());
            }
        }
        actual.sort();
        let mut registered = PROMPTS
            .iter()
            .map(|(name, _)| {
                let path = library.path(name).unwrap();
                assert!(!library.load(name).unwrap().trim().is_empty());
                path
            })
            .collect::<Vec<_>>();
        registered.sort();
        assert_eq!(actual, registered);
        assert!(library.load("obsolete_prompt").is_err());
    }

    #[test]
    fn required_model_tools_cannot_silently_disappear() {
        assert!(ensure_declared_tools_bound("candidate", &json!({})).is_err());
        assert!(ensure_declared_tools_bound("proof", &json!({})).is_err());
        assert!(ensure_declared_tools_bound("candidate", &json!({
            "context":{"task":{"public":{"supporting_definitions":["import CleverImports"]}}}
        })).is_ok());
        assert!(
            ensure_declared_tools_bound(
                "proof",
                &json!({
                    "goal":{"support":["import CleverImports"],"source":"def problem_spec := True",
                    "proposition":"True"}
                })
            )
            .is_ok()
        );
        assert!(ensure_declared_tools_bound("independent_judge", &json!({})).is_ok());
    }
}
#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum RuntimeArtifact {
    PublicNlfp,
    SpecificationSource,
    TrainingReconstruction,
    LearningLesson,
    AggregateUpdate,
    OperationSchema,
}

fn stage_request(role: &str, operation: &str, schema: &str, data: Value) -> Value {
    let artifact = match role {
        "encode" => RuntimeArtifact::PublicNlfp,
        "candidate" | "repair" | "semantic_correction" => RuntimeArtifact::SpecificationSource,
        "reconstruction" => RuntimeArtifact::TrainingReconstruction,
        "learning" => RuntimeArtifact::LearningLesson,
        "aggregate" => RuntimeArtifact::AggregateUpdate,
        _ => RuntimeArtifact::OperationSchema,
    };
    json!({"operation":operation,"response_schema":schema,"input":data,
        "stage_contract":{"schema":"native-runtime-stage/v1","role":role,
            "expected_artifact":artifact,"owner":"runtime",
            "learned_prompt_authority":"advisory_within_current_stage",
            "can_replace_stage":false}})
}

fn public_lean_tool_support(role: &str, data: &Value) -> Option<Vec<String>> {
    if !matches!(role, "candidate" | "repair") {
        return None;
    }
    data["context"]["task"]["public"]["supporting_definitions"]
        .as_array()?
        .iter()
        .map(|value| value.as_str().map(str::to_owned))
        .collect()
}
fn exact_proof_tool_context(role: &str, data: &Value) -> Option<(Vec<String>, String, String)> {
    if role != "proof" {
        return None;
    }
    let support = data["goal"]["support"]
        .as_array()?
        .iter()
        .map(|value| value.as_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>()?;
    let source = data["goal"]["source"].as_str()?.to_owned();
    let proposition = data["goal"]["proposition"].as_str()?.to_owned();
    if source.is_empty() || proposition.is_empty() {
        return None;
    }
    Some((support, source, proposition))
}

fn ensure_declared_tools_bound(role: &str, data: &Value) -> Result<()> {
    let contract = agents::contract(role)?;
    ensure!(
        !contract.tools.contains(&Tool::CheckPublicLean)
            || public_lean_tool_support(role, data).is_some(),
        "agent {role} is missing its public Lean tool binding"
    );
    ensure!(
        !contract.tools.contains(&Tool::CheckExactLeanProof)
            || exact_proof_tool_context(role, data).is_some(),
        "agent {role} is missing its immutable Lean proof tool binding"
    );
    Ok(())
}

#[derive(Clone)]
pub struct Runtime {
    pub llm: LlmClient,
    pub project: PathBuf,
    pub work: PathBuf,
    prompt: Arc<String>,
    stage_duties: Arc<String>,
    bridge_guidance: Arc<String>,
    #[cfg(test)]
    reviewer_guidance: Arc<String>,
    pub(super) guidance_arm: super::GuidanceArm,
    counter: Arc<AtomicU64>,
    lean: MachineGate,
    lean_path: PathBuf,
    one_shot_checks: bool,
    check_cache: Arc<CheckCache>,
    point_cache: Arc<PointCache>,
    lean_repl: Arc<
        tokio::sync::OnceCell<std::result::Result<Arc<super::lean_repl::LeanReplPool>, String>>,
    >,
}

impl crate::method::model::LeanToolBackend for Runtime {
    fn safe_source(source: &str) -> Result<()> {
        Runtime::safe_source(source)
    }

    async fn check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> Result<crate::method::model::LeanCheck> {
        let checked = Runtime::check(self, support, source, suffix, proof).await?;
        Ok(crate::method::model::LeanCheck {
            ok: checked.ok,
            diagnostic: checked.diagnostic,
        })
    }
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Point {
    pub arguments: Vec<Value>,
    pub output: Value,
}
impl Point {
    pub fn proposition(&self) -> Result<String> {
        self.proposition_with_polarity(true)
    }
    pub(crate) fn typed_proposition(&self, desc: &TypeDesc) -> Result<String> {
        self.proposition_with_mode_desc(true, false, Some(desc))
    }
    fn proposition_with_polarity(&self, positive: bool) -> Result<String> {
        self.proposition_with_mode(positive, false)
    }
    pub(super) fn dummy_proposition(&self, positive: bool) -> Result<String> {
        self.proposition_with_mode(positive, true)
    }
    fn proposition_with_mode(&self, positive: bool, dummy: bool) -> Result<String> {
        self.proposition_with_mode_desc(positive, dummy, None)
    }
    fn proposition_with_mode_desc(
        &self,
        positive: bool,
        dummy: bool,
        desc: Option<&TypeDesc>,
    ) -> Result<String> {
        ensure!(!self.arguments.is_empty(), "zero-arity task unsupported");
        let (args, output) = if let Some(desc) = desc {
            let (args, output) = desc.decode_point(&self.arguments, &self.output)?;
            (
                args.iter()
                    .map(crate::runtime::lean_interop::typed_argument)
                    .collect::<Result<Vec<_>>>()?,
                crate::runtime::lean_interop::typed_argument(&output)?,
            )
        } else {
            (
                self.arguments
                    .iter()
                    .map(literal)
                    .collect::<Result<Vec<_>>>()?,
                literal(&self.output)?,
            )
        };
        let proposition = if dummy {
            let binders = "_ ".repeat(self.arguments.len()).trim_end().to_owned();
            format!(
                "problem_spec (fun {binders} => {}) {}",
                output,
                args.iter()
                    .map(|a| format!("({a})"))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        } else {
            format!(
                "∀ implementation, implementation {} = ({}) → {}(problem_spec implementation {})",
                args.iter()
                    .map(|a| format!("({a})"))
                    .collect::<Vec<_>>()
                    .join(" "),
                output,
                if positive { "" } else { "¬ " },
                args.iter()
                    .map(|a| format!("({a})"))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        Ok(if dummy && !positive {
            format!("¬ ({proposition})")
        } else {
            proposition
        })
    }
}
pub fn literal(value: &Value) -> Result<String> {
    Ok(match value {
        Value::Object(m) if m.get("type") == Some(&Value::String("bool".into())) => m
            .get("value")
            .and_then(Value::as_bool)
            .context("invalid tagged bool")?
            .to_string(),
        Value::Object(m) if m.get("type") == Some(&Value::String("str".into())) => {
            serde_json::to_string(
                m.get("value")
                    .and_then(Value::as_str)
                    .context("invalid tagged string")?,
            )?
        }
        Value::Object(m) if m.get("type") == Some(&Value::String("int".into())) => {
            let s = m
                .get("value")
                .and_then(Value::as_str)
                .context("invalid tagged int")?;
            ensure!(
                !s.trim_start_matches('-').is_empty()
                    && s.trim_start_matches('-')
                        .bytes()
                        .all(|c| c.is_ascii_digit()),
                "invalid tagged integer digits"
            );
            s.to_owned()
        }
        Value::Object(m) if m.get("type") == Some(&Value::String("fraction".into())) => {
            let num = m
                .get("numerator")
                .and_then(Value::as_str)
                .context("missing fraction numerator")?;
            let den = m
                .get("denominator")
                .and_then(Value::as_str)
                .context("missing fraction denominator")?;
            ensure!(
                !num.trim_start_matches('-').is_empty()
                    && num
                        .trim_start_matches('-')
                        .bytes()
                        .all(|c| c.is_ascii_digit())
                    && !den.is_empty()
                    && den.bytes().all(|c| c.is_ascii_digit())
                    && den != "0",
                "invalid tagged fraction"
            );
            format!("({num} / {den} : Rat)")
        }
        Value::Object(m) if m.get("type") == Some(&Value::String("list".into())) => format!(
            "[{}]",
            m.get("items")
                .and_then(Value::as_array)
                .context("invalid tagged list")?
                .iter()
                .map(literal)
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Value::Object(m) if m.get("type") == Some(&Value::String("tuple".into())) => format!(
            "({})",
            m.get("items")
                .and_then(Value::as_array)
                .context("invalid tagged tuple")?
                .iter()
                .map(literal)
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Value::Bool(v) => v.to_string(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => serde_json::to_string(s)?,
        Value::Array(values) => format!(
            "[{}]",
            values
                .iter()
                .map(literal)
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Value::Object(m) if m.len() == 1 && m.get("tuple").is_some() => format!(
            "({})",
            m["tuple"]
                .as_array()
                .context("tuple needs array")?
                .iter()
                .map(literal)
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Value::Object(m) if m.len() == 1 && m.get("some").is_some() => {
            format!("some ({})", literal(&m["some"])?)
        }
        Value::Object(m) if m.len() == 1 && m.get("none") == Some(&Value::Bool(true)) => {
            "none".into()
        }
        _ => anyhow::bail!("unsupported concrete point value"),
    })
}
fn validate_proof(proof: &str) -> Result<()> {
    let proof = proof.trim();
    ensure!(
        !proof.contains("```"),
        ValidationFeedback::new(
            "proof_markdown_fence",
            "The proof field must contain only a Lean by-term, without Markdown fences. Keep the required outer json response fence; do not put a lean fence inside the proof string."
        )
    );
    let body = proof
        .strip_prefix("by")
        .filter(|body| body.is_empty() || body.starts_with(char::is_whitespace));
    ensure!(
        body.is_some(),
        ValidationFeedback::new(
            "proof_by_term_required",
            "Return one JSON object with a string proof field beginning with the Lean keyword by followed by whitespace and tactics. Do not return a theorem declaration, explanation, or a non-by proof term."
        )
    );
    ensure!(
        !body.unwrap().trim().is_empty(),
        ValidationFeedback::new(
            "proof_empty_body",
            "The proof string needs tactics after by; an empty by-term is not a proof."
        )
    );
    Runtime::safe_source(proof).context(ValidationFeedback::new("proof_source_rejected", "Use an ordinary Lean tactic proof of the exact immutable proposition. Do not add declarations, trust bypasses, sorry/admit, new axioms, unsafe code, metaprogramming commands, imports, or options. Keep comments and strings properly terminated."))
}

fn proof_recovery_data(attempt: usize, max_attempts: usize, previous: Option<&Check>) -> Value {
    json!({"attempt": attempt, "max_attempts": max_attempts,
        "previous_diagnostic": previous.map(|check| check.diagnostic.as_str())})
}

/// Read-only public dependency context for the exact supplied source. The shared
/// resolver never opens other task files. Its historical reference-oriented key
/// is renamed here: a candidate proof request is not a canonical-oracle query.
fn proof_request_data(
    repository: &Path,
    support: &[String],
    source: &str,
    proposition: &str,
    diagnostic: &str,
) -> Result<Value> {
    let mut dependencies = super::bridge::reference_context(repository, support, source)?;
    let object = dependencies
        .as_object_mut()
        .context("library dependency context must be an object")?;
    object.remove("reference_specification");
    object.insert("specification_source".into(), json!(source));
    object.insert("interpretation".into(), json!("Reviewed public library dependencies of the supplied specification source and immutable target; not a canonical oracle or an independent reference."));
    Ok(
        json!({"goal":{"support":support,"source":source,"proposition":proposition,
        "dependencies":dependencies},"attempt":{"guidance":null,"diagnostic":diagnostic,
        "attempt":1,"max_attempts":3,"previous_diagnostic":null}}),
    )
}

/// Offline-validated concrete scaffolds for the two CLEVER cases whose
/// propositions are closed only after the supplied input/output is substituted.
/// This is deliberately a narrow admission table: it is not an evaluator and
/// never supplies a truth result.  The returned by-term is still sent through
/// `check`, including the #print axioms audit, and the normal receipt path.
fn point_proof_search(source: &str) -> String {
    // Unfold local wrappers without replacing an arbitrary implementation by a
    // constant completion. After point rewriting, dependent get/index proofs may
    // still mention h_output even when the displayed goal is closed.
    // generalize_proofs removes only proof-term dependencies (proof irrelevance).
    // clear is permitted to fail: genuine higher-order dependencies must remain.
    let names = source
        .lines()
        .filter_map(|line| {
            let line = line.trim_start();
            let line = line
                .strip_prefix("private ")
                .or_else(|| line.strip_prefix("protected "))
                .unwrap_or(line);
            let rest = line
                .strip_prefix("def ")
                .or_else(|| line.strip_prefix("abbrev "))?;
            let name = rest
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
                .next()?;
            (!name.is_empty()).then_some(name)
        })
        .collect::<Vec<_>>();
    let unfold = if names.is_empty() {
        "".to_owned()
    } else {
        format!("  all_goals try simp_all only [{}]\n", names.join(", "))
    };
    // After output rewriting, recursive helpers may only become concrete after
    // simp's ordinary list/string reductions. Try this as a solved alternative
    // so an unsuccessful simplification cannot mutate the remaining search.
    let concrete_helpers = if names.is_empty() {
        String::new()
    } else {
        format!(
            "  all_goals try (solve | simp_all [{}] <;> (first | decide +revert | aesop))\n",
            names.join(", ")
        )
    };
    // These are equivalences, not finite approximations: move an existing
    // bound outside the divisor premise and normalize the successor guard.
    // Finite expansion uses only bounds already present in the proposition.
    let guards = "  all_goals try simp_rw [show ∀ (n : Nat) (p : Nat → Prop), (∀ x, x ∣ n → x < n → p x) ↔ (∀ x, x < n → x ∣ n → p x) from by intros; constructor <;> intros h x h₁ h₂ <;> exact h x h₂ h₁]\n  all_goals try simp_rw [show ∀ i n : Nat, (i + 1 < n) ↔ i < n - 1 from by omega]\n";
    // Normalize an existential substring decomposition to the library infix
    // relation. This branch must solve the original goal or restore it.
    let infix = if source.contains(" ++ ") && source.contains("∃") {
        r#"  all_goals try (solve
    | have nlspec_infix {α : Type} (xs ys : List α) :
          (∃ a b : List α, xs = a ++ ys ++ b) ↔ ys <:+: xs := by
        constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, h.symm⟩
      repeat rw [nlspec_infix]
      simp [List.infix_cons_iff])
"#
    } else {
        ""
    };
    // The reviewed library supplies a proved iff for its noncomputable
    // predicate. Do not unfold arbitrary imports or change the target.
    let helpers = if source.contains("balanced_paren_non_computable") {
        "  all_goals try simp_rw [balanced_paren_non_computable_iff_check]\n"
    } else {
        ""
    };
    // Preserve the pre-expansion search as an atomic solved alternative. Early
    // finite expansion can otherwise obscure output equalities in dependent
    // index proofs; a failed alternative must restore its original context.
    let baseline = "  all_goals try (solve | (try simp_all <;> generalize_proofs <;> try clear h_output <;> try clear implementation <;> (first | native_decide +revert | decide +revert | norm_num [Rat.floor])))\n";
    // The equivalence enumerates the two ordered positions structurally.
    let pairs = if source.contains(" ++ ") && source.contains("∃") {
        r#"  all_goals try
    solve
    | have nlspec_ordered_pair_iff (α : Type _) (xs : List α) (P : α → α → Prop) :
          (∃ pre mid post x y, xs = pre ++ x :: (mid ++ y :: post) ∧ P x y) ↔
            List.rec (motive := fun _ => Prop) False
              (fun x tail ih => (∃ y, ∃ _ : y ∈ tail, P x y) ∨ ih) xs := by
        induction xs with
        | nil =>
          constructor
          · rintro ⟨pre, mid, post, x, y, heq, _⟩
            cases pre <;> simp at heq
          · exact False.elim
        | cons a tail ih =>
          change _ ↔ (∃ y, ∃ _ : y ∈ tail, P a y) ∨ _
          rw [← ih]
          constructor
          · rintro ⟨pre, mid, post, x, y, heq, hp⟩
            cases pre with
            | nil =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj heq
              exact Or.inl ⟨y, List.mem_iff_append.mpr ⟨mid, post, rfl⟩, hp⟩
            | cons b pre =>
              exact Or.inr ⟨pre, mid, post, x, y, (List.cons.inj heq).2, hp⟩
          · rintro (⟨y, hy, hp⟩ | ⟨pre, mid, post, x, y, heq, hp⟩)
            · obtain ⟨mid, post, rfl⟩ := List.mem_iff_append.mp hy
              exact ⟨[], mid, post, a, y, rfl, hp⟩
            · exact ⟨a :: pre, mid, post, x, y, congrArg (List.cons a) heq, hp⟩
      try simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [nlspec_ordered_pair_iff]
      dsimp only
      simp_all only [List.exists_mem_cons, List.exists_mem_nil, or_false]
      all_goals try clear nlspec_ordered_pair_iff
      all_goals try simp_all
      all_goals generalize_proofs
      all_goals try clear h_output
      all_goals try clear implementation
      all_goals solve | decide +revert | norm_num [Rat.floor] | aesop
"#
    } else {
        ""
    };
    format!(
        "by\n  intro implementation h_output\n{unfold}{infix}{helpers}{guards}  all_goals try (generalize_proofs; clear h_output; clear implementation; native_decide +revert)\n{baseline}{pairs}{concrete_helpers}  all_goals try simp_all only [String.length, List.length_cons, List.length_nil, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right', Nat.exists_lt_succ_right, Nat.exists_lt_succ_right']\n  all_goals try simp_all\n  all_goals generalize_proofs\n  all_goals try clear h_output\n  all_goals try clear implementation\n  all_goals solve | native_decide +revert | decide +revert | norm_num [Rat.floor] | constructor | aesop"
    )
}

#[derive(Clone, Serialize)]
pub struct Check {
    pub ok: bool,
    pub definitive_rejection: bool,
    pub artifact: String,
    pub diagnostic: String,
    pub native: bool,
}
/// Preserve the source link even when an awaited check is cancelled or fails
/// before returning a Check. These UNKNOWN receipts are never cache successes.
struct PendingCheckReceipt {
    source: PathBuf,
    backend: &'static str,
    started: std::time::Instant,
    finished: bool,
}
impl PendingCheckReceipt {
    fn new(source: &Path, backend: &'static str) -> Self {
        Self {
            source: source.to_owned(),
            backend,
            started: std::time::Instant::now(),
            finished: false,
        }
    }
    fn repl_error(&mut self, error: anyhow::Error) -> Result<Check> {
        let timed_out = error.is::<super::lean_repl::LeanReplRequestTimeout>();
        let diagnostic = format!(
            "Lean REPL {} (UNKNOWN): {error:#}",
            if timed_out { "timeout" } else { "error" }
        );
        self.unknown(
            diagnostic.clone(),
            if timed_out { "timeout" } else { "error" },
        )?;
        self.finished = true;
        let artifact = self
            .source
            .with_extension("result.json")
            .display()
            .to_string();
        if timed_out {
            Ok(Check {
                ok: false,
                definitive_rejection: false,
                artifact,
                diagnostic,
                native: false,
            })
        } else {
            Err(error.context(format!("Lean check receipt: {artifact}")))
        }
    }
    fn unknown(&self, diagnostic: String, outcome: &str) -> Result<()> {
        let artifact = self.source.with_extension("result.json");
        let checked = Check {
            ok: false,
            definitive_rejection: false,
            artifact: artifact.display().to_string(),
            diagnostic,
            native: false,
        };
        atomic_json(&artifact, &checked)?;
        atomic_json(
            &self.source.with_extension("timing.json"),
            &json!({"backend":self.backend,"outcome":outcome,"request_wall_seconds":self.started.elapsed().as_secs_f64()}),
        )
    }
}
impl Drop for PendingCheckReceipt {
    fn drop(&mut self) {
        if !self.finished {
            let _ = self.unknown(
                "Lean check interrupted before result persisted (UNKNOWN)".into(),
                "interrupted",
            );
        }
    }
}

/// Structured point outcome for callers that need an actionable per-case audit
/// link even when neither polarity is proved. UNKNOWN is never a false label.
pub struct PointTruth {
    pub proven: Option<(bool, Check)>,
    pub audit_receipt: PathBuf,
}

impl Runtime {
    #[cfg(test)]
    pub async fn new(llm: LlmClient, repository: &Path, work: PathBuf) -> Result<Self> {
        Self::new_with_guidance_and_lean_concurrency(
            llm,
            repository,
            work,
            super::GuidanceArm::Learned,
            false,
            16,
        )
        .await
    }

    pub(super) async fn new_with_guidance(
        llm: LlmClient,
        repository: &Path,
        work: PathBuf,
        guidance_arm: super::GuidanceArm,
        one_shot_checks: bool,
    ) -> Result<Self> {
        Self::new_with_guidance_and_lean_concurrency(
            llm,
            repository,
            work,
            guidance_arm,
            one_shot_checks,
            16,
        )
        .await
    }

    async fn build_lean_support(
        repository: &Path,
        work: &Path,
        lean: &MachineGate,
    ) -> Result<PathBuf> {
        tokio::fs::create_dir_all(work).await?;
        let work = work.canonicalize()?;
        let lean_path = work.join("support");
        let improved_lean_path = lean_path.join("improved");
        let original_lean_path = lean_path.join("original");
        tokio::fs::create_dir_all(&improved_lean_path).await?;
        tokio::fs::create_dir_all(&original_lean_path).await?;
        let lease = lean.acquire().await?;
        // A cold CleverImports build has repeatedly exceeded the historical
        // 60-second startup cap. Bound setup separately from proof attempts;
        // this does not expand a task's compilation/repair/proof budgets.
        let support_timeout = Duration::from_secs(180);
        let spec = ProcessSpec::new(
            "lake",
            ProcessLimits::new(support_timeout, Duration::from_secs(2), 262144)
                .map_err(anyhow::Error::msg)?,
        )
        .map_err(anyhow::Error::msg)?
        .arg("-d")
        .arg(repository)
        .arg("env")
        .arg("lean")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("LEAN_PATH", "")
        .arg("-R")
        .arg(repository.join("clever-improving"))
        .arg("-o")
        .arg(improved_lean_path.join("CleverImports.olean"))
        .arg(repository.join("clever-improving/CleverImports.lean"))
        .own_process_group();
        let started = std::time::Instant::now();
        let checked = spawn_admitted(spec, lease).wait().await;
        let (outcome, ready) = match &checked {
            ProcessOutcome::Exited { status, .. } if status.success() => ("exited_success", true),
            ProcessOutcome::Exited { .. } => ("exited_failure", false),
            ProcessOutcome::TimedOut { .. } => ("timed_out", false),
            ProcessOutcome::Cancelled { .. } => ("cancelled", false),
            ProcessOutcome::Error(_) => ("process_error", false),
        };
        let failure_detail = match &checked {
            ProcessOutcome::Error(error) => Some(error.to_string()),
            ProcessOutcome::Exited { status, .. } if !status.success() => {
                Some(format!("Lean support exited with {status}"))
            }
            _ => None,
        };
        atomic_json(
            &lean_path.join("startup-receipt.json"),
            &json!({
                "schema":"native-lean-support-startup/v1", "outcome":outcome,
                "ready":ready, "timeout_seconds":support_timeout.as_secs(),
                "wall_seconds":started.elapsed().as_secs_f64(),
                "failure_detail":failure_detail,
                "scope":"Lean support initialization only; no model request or semantic validation"
            }),
        )?;
        ensure!(
            ready,
            "native Lean support compilation unavailable ({outcome}); no model requests started; see lean-work/support/startup-receipt.json"
        );
        // The production REPL header imports this reviewed dataset module. Keep
        // its compiled namespace in the run-local LEAN_PATH; CleverImports alone
        // does not provide the `CleverDataset` module prefix.
        let improved_problem =
            repository.join("clever-improving/CleverDataset/ImprovedMickey/Problem10.lean");
        if improved_problem.is_file() {
            let improved_output =
                improved_lean_path.join("CleverDataset/ImprovedMickey/Problem10.olean");
            if let Some(parent) = improved_output.parent() {
                tokio::fs::create_dir_all(parent).await?;
            }
            let improved_spec = ProcessSpec::new(
                "lake",
                ProcessLimits::new(support_timeout, Duration::from_secs(2), 262144)
                    .map_err(anyhow::Error::msg)?,
            )
            .map_err(anyhow::Error::msg)?
            .arg("-d")
            .arg(repository)
            .arg("env")
            .arg("lean")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("LEAN_PATH", &improved_lean_path)
            .arg("-R")
            .arg(repository.join("clever-improving"))
            .arg("-o")
            .arg(&improved_output)
            .arg(&improved_problem)
            .own_process_group();
            let improved_lease = lean.acquire().await?;
            let improved_checked = spawn_admitted(improved_spec, improved_lease).wait().await;
            ensure!(
                matches!(improved_checked, ProcessOutcome::Exited { status, .. } if status.success()),
                "native improved CLEVER support compilation unavailable; no model requests started"
            );
        }
        // Original CLEVER paper tasks import `Imports.AllImports`, while the
        // improved/native path uses `CleverImports`. Compile the original
        // public support module into the same isolated search path so paper
        // smoke runs do not fail before any semantic/proof work begins.
        let original_support = repository.join("clever/src/lean4/Imports/AllImports.lean");
        if original_support.is_file() {
            let original_output = original_lean_path.join("Imports/AllImports.olean");
            if let Some(parent) = original_output.parent() {
                tokio::fs::create_dir_all(parent).await?;
            }
            let original_spec = ProcessSpec::new(
                "lake",
                ProcessLimits::new(support_timeout, Duration::from_secs(2), 262144)
                    .map_err(anyhow::Error::msg)?,
            )
            .map_err(anyhow::Error::msg)?
            .arg("-d")
            .arg(repository)
            .arg("env")
            .arg("lean")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("LEAN_PATH", "")
            .arg("-R")
            .arg(repository.join("clever/src/lean4"))
            .arg("-o")
            .arg(&original_output)
            .arg(&original_support)
            .own_process_group();
            let original_lease = lean.acquire().await?;
            let original_checked = spawn_admitted(original_spec, original_lease).wait().await;
            ensure!(
                matches!(original_checked, ProcessOutcome::Exited { status, .. } if status.success()),
                "native original CLEVER support compilation unavailable; no model requests started"
            );
        }
        Ok(lean_path)
    }

    pub(super) async fn new_with_guidance_and_lean_concurrency(
        llm: LlmClient,
        repository: &Path,
        work: PathBuf,
        guidance_arm: super::GuidanceArm,
        one_shot_checks: bool,
        lean_concurrency: usize,
    ) -> Result<Self> {
        let prompts = PromptLibrary::new(repository);
        let prompt = prompts.load("rust_bridge_experiment_protocol")?;
        let stage_duties = String::new();
        let bridge_guidance = String::new();
        #[cfg(test)]
        let reviewer_guidance = prompts.load("rust_bridge_experiment_review")?;
        let lean = MachineGate::lean(Some(lean_concurrency)).await?;
        let lean_path = Self::build_lean_support(repository, &work, &lean).await?;
        let runtime = Self {
            llm,
            project: repository.to_owned(),
            work,
            prompt: Arc::new(prompt),
            stage_duties: Arc::new(stage_duties),
            bridge_guidance: Arc::new(bridge_guidance),
            #[cfg(test)]
            reviewer_guidance: Arc::new(reviewer_guidance),
            guidance_arm,
            counter: Arc::new(AtomicU64::new(0)),
            lean,
            lean_path,
            one_shot_checks,
            check_cache: Arc::new(std::sync::Mutex::new(HashMap::new())),
            point_cache: Arc::new(PointCache::default()),
            lean_repl: Arc::new(tokio::sync::OnceCell::new()),
        };
        let ready=runtime.check(&["import CleverImports".into()],"def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x + 1","theorem nlspec_checked_ready : problem_spec (fun _ => 3) 2 := by\n  unfold problem_spec\n  native_decide\n#print axioms nlspec_checked_ready",true).await?;
        ensure!(
            ready.ok,
            "native Lean proof/axiom readiness failed: {}",
            ready.artifact
        );
        Ok(runtime)
    }
    pub fn bridge_guidance(&self) -> &str {
        &self.bridge_guidance
    }
    #[cfg(test)]
    pub fn reviewer_guidance(&self) -> &str {
        &self.reviewer_guidance
    }
    pub async fn ask_with_system_prompt<T: DeserializeOwned, F>(
        &self,
        system_prompt: &str,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
        validate: F,
    ) -> Result<T>
    where
        F: FnMut(&T) -> Result<()>,
    {
        agents::validate_input(role, data.get("context").unwrap_or(&data))?;
        self.llm
            .json_validated(
                role,
                &format!(
                    "{}\n\n{system_prompt}\n\n{}",
                    self.prompt, self.stage_duties
                ),
                &stage_request(role, operation, schema, data),
                validate,
            )
            .await
    }
    pub async fn ask_rig_with_system_prompt<T: DeserializeOwned, F>(
        &self,
        system_prompt: &str,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
        validate: F,
    ) -> Result<T>
    where
        F: FnMut(&T) -> Result<()>,
    {
        agents::validate_input(role, data.get("context").unwrap_or(&data))?;
        crate::method::model::ask_validated(
            &self.llm,
            role,
            &format!(
                "{}\n\n{system_prompt}\n\n{}",
                self.prompt, self.stage_duties
            ),
            &stage_request(role, operation, schema, data),
            crate::method::model::StageTools::<Runtime>::None,
            validate,
        )
        .await
    }
    pub async fn ask<T: DeserializeOwned>(
        &self,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
    ) -> Result<T> {
        self.ask_validated(role, operation, schema, data, |_| Ok(()))
            .await
    }
    pub async fn ask_validated<T, F>(
        &self,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
        validate: F,
    ) -> Result<T>
    where
        T: DeserializeOwned,
        F: FnMut(&T) -> Result<()>,
    {
        agents::validate_input(role, data.get("context").unwrap_or(&data))?;
        self.llm
            .json_validated(
                role,
                &format!("{}\n\n{}", self.prompt, self.stage_duties),
                &stage_request(role, operation, schema, data),
                validate,
            )
            .await
    }
    pub async fn ask_rig_validated<T, F>(
        &self,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
        validate: F,
    ) -> Result<T>
    where
        T: DeserializeOwned,
        F: FnMut(&T) -> Result<()>,
    {
        agents::validate_input(role, data.get("context").unwrap_or(&data))?;
        ensure_declared_tools_bound(role, &data)?;
        let tools = if let Some(support) = public_lean_tool_support(role, &data) {
            agents::require_tool(role, Tool::CheckPublicLean)?;
            crate::method::model::StageTools::PublicLean {
                runtime: self.clone(),
                support,
            }
        } else if let Some((support, source, proposition)) = exact_proof_tool_context(role, &data) {
            agents::require_tool(role, Tool::CheckExactLeanProof)?;
            crate::method::model::StageTools::ProofLean {
                runtime: self.clone(),
                support,
                source,
                proposition,
            }
        } else {
            crate::method::model::StageTools::<Runtime>::None
        };
        crate::method::model::ask_validated(
            &self.llm,
            role,
            &format!("{}\n\n{}", self.prompt, self.stage_duties),
            &stage_request(role, operation, schema, data),
            tools,
            validate,
        )
        .await
    }
    pub fn safe_source(source: &str) -> Result<()> {
        crate::datasets::audit_native_lean_fragment(source)
    }
    pub fn checked_point_receipt(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        positive: bool,
        dummy: bool,
    ) -> Result<Option<(Check, PathBuf)>> {
        self.checked_point_receipt_typed(support, source, point, positive, dummy, None)
    }
    pub fn checked_point_receipt_typed(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        positive: bool,
        dummy: bool,
        desc: Option<&TypeDesc>,
    ) -> Result<Option<(Check, PathBuf)>> {
        let mut key = PointKey {
            support: support.to_vec(),
            source: source.to_owned(),
            proposition: point.proposition_with_mode_desc(positive, dummy, desc)?,
            positive,
            model_assisted: false,
        };
        Ok(self
            .point_cache
            .success(&key)
            .or_else(|| {
                key.model_assisted = true;
                self.point_cache.success(&key)
            })
            .map(|success| (success.checked, success.audit_receipt)))
    }

    pub async fn shutdown_lean_repl(&self) -> Result<()> {
        if let Some(Ok(pool)) = self.lean_repl.get() {
            pool.close()
                .await
                .context("shutting down persistent Lean REPL pool")?;
        }
        Ok(())
    }

    pub async fn check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> Result<Check> {
        self.llm.circuit().check().await?;
        self.lean_checker()
            .check(support, source, suffix, proof)
            .await
    }
    fn lean_checker(&self) -> LeanChecker<'_> {
        LeanChecker {
            project: &self.project,
            work: &self.work,
            lean_path: &self.lean_path,
            one_shot_checks: self.one_shot_checks,
            counter: &self.counter,
            lean: &self.lean,
            circuit: Some(self.llm.circuit()),
            check_cache: &self.check_cache,
            point_cache: &self.point_cache,
            lean_repl: &self.lean_repl,
        }
    }
    pub async fn point_truth(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        model_proof: bool,
    ) -> Result<Option<(bool, Check)>> {
        let outcome = self
            .point_truth_with_receipt(support, source, point, model_proof)
            .await?;
        // Compatibility callers intentionally discard the journal link; callers
        // preparing fixed suites should use the structured helper instead.
        drop(outcome.audit_receipt);
        Ok(outcome.proven)
    }

    pub async fn point_truth_with_receipt(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        model_proof: bool,
    ) -> Result<PointTruth> {
        self.point_truth_with_receipt_mode(support, source, point, model_proof, None, false)
            .await
    }
    pub(super) async fn point_truth_with_receipt_mode(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        model_proof: bool,
        expected: Option<bool>,
        rig_agent: bool,
    ) -> Result<PointTruth> {
        self.point_truth_with_receipt_mode_typed(
            support,
            source,
            point,
            model_proof,
            expected,
            rig_agent,
            None,
        )
        .await
    }
    pub(super) async fn point_truth_with_receipt_mode_typed(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        model_proof: bool,
        expected: Option<bool>,
        rig_agent: bool,
        desc: Option<&TypeDesc>,
    ) -> Result<PointTruth> {
        self.llm.circuit().check().await?;
        let mut audit = match self
            .lean_checker()
            .point_truth_mode_typed(support, source, point, expected, desc)
            .await?
        {
            DeterministicPoint::Proven(truth, checked, audit_receipt) => {
                return Ok(PointTruth {
                    proven: Some((truth, checked)),
                    audit_receipt,
                });
            }
            DeterministicPoint::Unresolved(audit) => audit,
        };
        if model_proof && audit.status == "unresolved" {
            // Iterate a frozen deterministic snapshot; append every model check
            // to the same per-point journal, including failures and errors.
            let model_key = |positive, proposition: String| PointKey {
                support: support.to_vec(),
                source: source.to_owned(),
                proposition,
                positive,
                model_assisted: true,
            };
            // Look for either proved polarity before resampling a model proof.
            for attempt in audit.attempts.clone() {
                let key = model_key(attempt.positive, attempt.proposition);
                if let Some(success) = self.point_cache.success(&key) {
                    return audit.reuse_model_proof(key, success);
                }
            }
            for attempt in audit.attempts.clone() {
                let PointAttempt {
                    positive,
                    proposition,
                    name,
                    checked,
                    ..
                } = attempt;
                let key = model_key(positive, proposition.clone());
                let lease = self.point_cache.lease(key.clone());
                let _flight = lease.entry.flight.lock().await;
                if let Some(success) = lease.entry.success.get().cloned() {
                    return audit.reuse_model_proof(key, success);
                }
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields)]
                struct Proof {
                    proof: String,
                }
                audit.status = "model_pending";
                audit.pending_proposition = Some(proposition.clone());
                audit.persist()?;
                let mut request = match proof_request_data(
                    &self.project,
                    support,
                    source,
                    &proposition,
                    &checked.diagnostic,
                ) {
                    Ok(request) => request,
                    Err(error) => {
                        audit.status = "dependency_context_error";
                        audit.error =
                            Some("Reviewed public library dependency context unavailable".into());
                        audit.persist()?;
                        return Err(error
                            .context(format!("point proof audit: {}", audit.artifact.display())));
                    }
                };
                let checker_guidance;
                let operation = if expected.is_some() {
                    checker_guidance =
                        PromptLibrary::new(&self.project).load("rust_concrete_testcase_proof")?;
                    request["attempt"]["guidance"] = json!(checker_guidance);
                    "prove only the supplied concrete testcase proposition"
                } else {
                    "prove the exact immutable proposition using the reviewed dependency context; return only a Lean by-term in the proof field"
                };
                let mut last_proof = None;
                for recovery in 0..3 {
                    let attempt_started = std::time::Instant::now();
                    let progress = proof_recovery_data(recovery + 1, 3, last_proof.as_ref());
                    request["attempt"]["attempt"] = progress["attempt"].clone();
                    request["attempt"]["max_attempts"] = progress["max_attempts"].clone();
                    request["attempt"]["previous_diagnostic"] =
                        progress["previous_diagnostic"].clone();
                    let proof_operation = if recovery == 0 {
                        operation
                    } else {
                        "repair the exact Lean proof using the previous Lean diagnostic; apply the diagnostic-driven tactic ladder and preserve the proposition"
                    };
                    let answer = if rig_agent {
                        self.ask_rig_validated(
                            "proof",
                            proof_operation,
                            "{\"proof\":\"by ...\"}",
                            request.clone(),
                            |answer: &Proof| validate_proof(&answer.proof),
                        )
                        .await
                    } else {
                        self.ask_validated(
                            "proof",
                            proof_operation,
                            "{\"proof\":\"by ...\"}",
                            request.clone(),
                            |answer: &Proof| validate_proof(&answer.proof),
                        )
                        .await
                    };
                    let answer: Proof = match answer {
                        Ok(answer) => answer,
                        Err(error) => {
                            audit.status = "model_error";
                            audit.error = Some(error.to_string());
                            audit.persist()?;
                            return Err(error.context(format!(
                                "point proof audit: {}",
                                audit.artifact.display()
                            )));
                        }
                    };
                    let suffix = format!(
                        "theorem {name} : {proposition} := {}\n#print axioms {name}",
                        answer.proof
                    );
                    let checked = match self.check(support, source, &suffix, true).await {
                        Ok(checked) => checked,
                        Err(error) => {
                            audit.status = "check_error";
                            audit.error = Some(format!("{error:#}"));
                            audit.persist()?;
                            return Err(error.context(format!(
                                "point proof audit: {}",
                                audit.artifact.display()
                            )));
                        }
                    };
                    audit.record(
                        if recovery == 0 {
                            "model"
                        } else {
                            "model_recovery"
                        },
                        positive,
                        proposition.clone(),
                        name.clone(),
                        &checked,
                    )?;
                    if let Some(attempt) = audit.attempts.last_mut() {
                        attempt.timing_ms = attempt_started.elapsed().as_millis() as u64;
                    }
                    audit.persist()?;
                    if checked.ok {
                        let _ = lease.entry.success.set(PointSuccess {
                            checked: checked.clone(),
                            name: name.clone(),
                            audit_receipt: audit.artifact.clone(),
                        });
                        return Ok(PointTruth {
                            proven: Some((positive, checked)),
                            audit_receipt: audit.artifact,
                        });
                    }
                    if !should_retry_model_proof(&checked) {
                        break;
                    }
                    last_proof = Some(checked);
                }
            }
        }
        if audit.status != "request_unresolved" {
            audit.status = "unresolved";
        }
        audit.persist()?;
        Ok(PointTruth {
            proven: None,
            audit_receipt: audit.artifact,
        })
    }
}

/// Local proof checking needs no model client. Runtime and real-Lean tests use
/// this same process supervision, proof generator, and axiom audit.
struct LeanChecker<'a> {
    project: &'a Path,
    work: &'a Path,
    lean_path: &'a Path,
    one_shot_checks: bool,
    counter: &'a AtomicU64,
    lean: &'a MachineGate,
    circuit: Option<&'a crate::runtime::circuit::Circuit>,
    check_cache: &'a CheckCache,
    point_cache: &'a PointCache,
    lean_repl:
        &'a tokio::sync::OnceCell<std::result::Result<Arc<super::lean_repl::LeanReplPool>, String>>,
}
fn audit_print_target(suffix: &str) -> Option<&str> {
    let target = suffix
        .lines()
        .map(str::trim)
        .rfind(|line| !line.is_empty())?
        .strip_prefix("#print axioms ")?;
    (!target.is_empty()
        && target
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.')))
    .then_some(target)
}

/// Lean may wrap the axiom list over multiple lines. Require exactly one
/// complete report for the requested declaration, never another printed theorem.
fn process_target_audited(diagnostic: &str, target: &str) -> bool {
    let no_axioms = format!("'{target}' does not depend on any axioms");
    let depends = format!("'{target}' depends on axioms:");
    let mut reports = diagnostic
        .lines()
        .enumerate()
        .filter(|(_, line)| line.trim() == no_axioms || line.trim().starts_with(&depends));
    let Some((index, line)) = reports.next() else {
        return false;
    };
    if reports.next().is_some() {
        return false;
    }
    if line.trim() == no_axioms {
        return true;
    }
    let text = diagnostic
        .lines()
        .skip(index)
        .collect::<Vec<_>>()
        .join("\n");
    let Some(rest) = text.trim_start().strip_prefix(&depends) else {
        return false;
    };
    let Some(rest) = rest.trim_start().strip_prefix('[') else {
        return false;
    };
    let Some((axioms, _)) = rest.split_once(']') else {
        return false;
    };
    axioms.split(',').all(|axiom| {
        matches!(
            axiom.trim(),
            "propext"
                | "Classical.choice"
                | "Quot.sound"
                | "Lean.ofReduceBool"
                | "Lean.trustCompiler"
        )
    })
}

fn exact_audit_target(suffix: &str) -> Option<String> {
    let lines: Vec<_> = suffix
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    let target = lines.last()?.strip_prefix("#print axioms ")?;
    let valid = |name: &str| {
        !name.is_empty()
            && name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
    };
    let declaration = lines.iter().any(|line| {
        line.strip_prefix("theorem ")
            .or_else(|| line.strip_prefix("private theorem "))
            .is_some_and(|rest| {
                rest.split(|c: char| c.is_whitespace() || c == ':').next() == Some(target)
            })
    });
    (valid(target) && declaration).then(|| target.to_owned())
}

fn lean_path_for_support(base: &Path, support: &[String]) -> Result<std::ffi::OsString> {
    let mut original = false;
    let mut improved = false;
    for line in support.iter().flat_map(|fragment| fragment.lines()) {
        match line.trim() {
            "import Imports.AllImports" => original = true,
            "import CleverImports" | "import CleverDataset.ImprovedMickey.Problem10" => {
                improved = true
            }
            _ => {}
        }
    }
    ensure!(
        !(original && improved),
        "original and improved CLEVER support cannot share a Lean environment"
    );
    let selected = if original {
        base.join("original")
    } else if improved {
        base.join("improved")
    } else {
        base.to_owned()
    };
    Ok(std::env::join_paths([selected])?)
}

fn point_term_with_support(support: &[String], term: String, fallback: String) -> String {
    // A source-bound template may only use dependencies declared by that source.
    let has_problem10 = support
        .iter()
        .flat_map(|item| item.lines())
        .any(|line| line.trim() == "import CleverDataset.ImprovedMickey.Problem10");
    if term.contains("P010.") && !has_problem10 {
        fallback
    } else {
        term
    }
}

fn repl_body(support: &[String], source: &str, suffix: &str) -> Option<String> {
    let mut declarations = Vec::new();
    let mut saw_base_import = false;
    let mut saw_problem10_import = false;
    let mut saw_original_import = false;
    let mut declaration_started = false;
    for fragment in support {
        for line in fragment.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if trimmed == "import Imports.AllImports" {
                if saw_original_import || saw_base_import || saw_problem10_import {
                    return None;
                }
                saw_original_import = true;
                continue;
            }
            if trimmed == "import CleverImports"
                || trimmed == "import CleverDataset.ImprovedMickey.Problem10"
            {
                if declaration_started {
                    return None;
                }
                if trimmed == "import CleverImports" {
                    if saw_base_import || saw_original_import {
                        return None;
                    }
                    saw_base_import = true;
                } else {
                    if saw_problem10_import || saw_original_import {
                        return None;
                    }
                    saw_problem10_import = true;
                }
                continue;
            }
            if trimmed.starts_with("import ") {
                return None;
            }
            declaration_started = true;
            declarations.push(line);
        }
    }
    // The persistent header is the improved/native source. Original support and
    // mixed support must use a fresh process rather than gaining this dependency.
    if !saw_base_import
        || !saw_problem10_import
        || saw_original_import
        || source
            .lines()
            .chain(suffix.lines())
            .any(|line| line.trim_start().starts_with("import "))
    {
        return None;
    }
    Some(format!(
        "{}\n{}\n{}\n",
        declarations.join("\n"),
        source,
        suffix
    ))
}

type CheckCache =
    std::sync::Mutex<HashMap<CheckKey, Arc<tokio::sync::OnceCell<Result<Check, String>>>>>;

struct CheckLease<'a> {
    cache: &'a CheckCache,
    key: CheckKey,
    cell: Arc<tokio::sync::OnceCell<Result<Check, String>>>,
}
impl Drop for CheckLease<'_> {
    fn drop(&mut self) {
        let mut cache = self.cache.lock().unwrap();
        if !self
            .cell
            .get()
            .is_some_and(|result| result.as_ref().is_ok_and(|check| check.ok))
            && Arc::strong_count(&self.cell) == 2
            && cache
                .get(&self.key)
                .is_some_and(|cell| Arc::ptr_eq(cell, &self.cell))
        {
            cache.remove(&self.key);
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct CheckKey {
    support: Vec<String>,
    source: String,
    suffix: String,
    proof: bool,
}
// Run-local: project, imports/toolchain and axiom policy must remain immutable.
// Separate model-assisted successes from deterministic computation by key.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct PointKey {
    support: Vec<String>,
    source: String,
    proposition: String,
    positive: bool,
    model_assisted: bool,
}
#[derive(Clone)]
struct PointSuccess {
    checked: Check,
    name: String,
    audit_receipt: PathBuf,
}
#[derive(Default)]
struct PointEntry {
    success: std::sync::OnceLock<PointSuccess>,
    flight: Arc<tokio::sync::Mutex<()>>,
}
#[derive(Default)]
struct PointCache {
    entries: std::sync::Mutex<HashMap<PointKey, Arc<PointEntry>>>,
}
impl PointCache {
    fn lease(&self, key: PointKey) -> PointLease<'_> {
        let entry = self
            .entries
            .lock()
            .unwrap()
            .entry(key.clone())
            .or_default()
            .clone();
        PointLease {
            cache: self,
            key,
            entry,
        }
    }
    fn success(&self, key: &PointKey) -> Option<PointSuccess> {
        self.entries
            .lock()
            .unwrap()
            .get(key)?
            .success
            .get()
            .cloned()
    }
}
// Created before awaiting the flight lock. Dropping the last unsuccessful caller
// removes its entry even on error or future cancellation; waiters retain theirs.
struct PointLease<'a> {
    cache: &'a PointCache,
    key: PointKey,
    entry: Arc<PointEntry>,
}
impl Drop for PointLease<'_> {
    fn drop(&mut self) {
        let mut entries = self.cache.entries.lock().unwrap();
        if self.entry.success.get().is_none()
            && Arc::strong_count(&self.entry) == 2
            && entries
                .get(&self.key)
                .is_some_and(|entry| Arc::ptr_eq(entry, &self.entry))
        {
            entries.remove(&self.key);
        }
    }
}

enum DeterministicPoint {
    Proven(bool, Check, PathBuf),
    Unresolved(PointAudit),
}

/// One journal per invocation, independent of whether an enclosing fixed suite
/// is admitted. Check receipts retain exact Lean source and full diagnostics;
/// proposed labels are not substituted for the truth proved here.
#[derive(Clone, Serialize)]
struct PointAttempt {
    phase: &'static str,
    positive: bool,
    proposition: String,
    name: String,
    checked: Check,
    diagnostic_class: &'static str,
    timing_ms: u64,
}
#[derive(Clone, Serialize)]
struct PointAudit {
    schema: &'static str,
    artifact: PathBuf,
    point: Point,
    source: String,
    support: Vec<String>,
    dummy: bool,
    status: &'static str,
    truth: Option<bool>,
    error: Option<String>,
    pending_proposition: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reused_from_audit: Option<PathBuf>,
    attempts: Vec<PointAttempt>,
}
fn classify_check_diagnostic(diagnostic: &str, checked: &Check) -> &'static str {
    let parsed = classify_lean_diagnostic(diagnostic, checked.ok);
    if parsed == "compile_or_import_error" {
        parsed
    } else if checked.definitive_rejection
        && (diagnostic.contains("depends on axioms")
            || diagnostic.contains("sorryAx")
            || diagnostic.contains("admitAx")
            || diagnostic.contains("proof-trust"))
    {
        "trust_audit_failure"
    } else {
        parsed
    }
}

fn should_retry_model_proof(checked: &Check) -> bool {
    !checked.ok && !checked.definitive_rejection
}

fn classify_lean_diagnostic(diagnostic: &str, elaborated: bool) -> &'static str {
    if diagnostic.contains("timeout") || diagnostic.contains("TimedOut") {
        "timeout"
    } else if diagnostic.contains("cancelled") || diagnostic.contains("interrupted") {
        "interrupted"
    } else if diagnostic.contains("unknown module prefix")
        || diagnostic.contains("adapter declaration shape mismatch")
        || diagnostic
            .contains("problem_spec must expose implementation and every task argument explicitly")
        || diagnostic.contains("problem_spec implementation and task arguments must be explicit")
        || diagnostic.contains("unknown constant")
        || diagnostic.contains("error(lean.unknownIdentifier)")
        || diagnostic.contains("Unknown identifier")
        || diagnostic.contains("unexpected token")
        || diagnostic.contains("parser")
    {
        "compile_or_import_error"
    } else if elaborated
        && (diagnostic.contains("depends on axioms")
            || diagnostic.contains("sorryAx")
            || diagnostic.contains("admitAx")
            || diagnostic.contains("proof-trust"))
    {
        "trust_audit_failure"
    } else if elaborated {
        "proved"
    } else if diagnostic.trim().is_empty() {
        "empty_diagnostic"
    } else {
        "proof_rejected_or_unclassified"
    }
}

/// A missing `Decidable` instance in the candidate definition is a source
/// elaboration error. Keep this separate from proof diagnostics: a failed point
/// proof can report the same text without rejecting the candidate source.
fn source_decidable_elaboration_failure(diagnostic: &str, proof: bool) -> bool {
    if proof {
        return false;
    }
    let mut lines = diagnostic.lines();
    while let Some(line) = lines.next() {
        if line.contains("error: failed to synthesize")
            && lines
                .next()
                .is_some_and(|next| next.trim_start().starts_with("Decidable "))
        {
            return true;
        }
    }
    false
}

fn source_embedded_tactic_failure(diagnostic: &str, proof: bool) -> bool {
    !proof && diagnostic.contains("error: Tactic `") && diagnostic.contains("` failed")
}

impl PointAudit {
    fn reuse_model_proof(mut self, key: PointKey, success: PointSuccess) -> Result<PointTruth> {
        self.reused_from_audit = Some(success.audit_receipt);
        self.record(
            "model_proof_reuse",
            key.positive,
            key.proposition,
            success.name,
            &success.checked,
        )?;
        Ok(PointTruth {
            proven: Some((key.positive, success.checked)),
            audit_receipt: self.artifact,
        })
    }

    fn persist(&self) -> Result<()> {
        atomic_json(&self.artifact, self)
    }
    fn compile_error(&mut self, diagnostic: String) -> Result<anyhow::Error> {
        self.status = "proof_compile_error";
        self.error = Some(diagnostic.clone());
        self.pending_proposition = None;
        self.persist()?;
        Ok(
            anyhow::Error::new(crate::method::workflow::ProofCompileError(diagnostic))
                .context(format!("point proof audit: {}", self.artifact.display())),
        )
    }

    fn record(
        &mut self,
        phase: &'static str,
        positive: bool,
        proposition: String,
        name: String,
        checked: &Check,
    ) -> Result<()> {
        let timing_path = checked
            .artifact
            .strip_suffix(".result.json")
            .map(|base| format!("{base}.timing.json"))
            .unwrap_or_else(|| format!("{}.timing.json", checked.artifact));
        let timing_ms = std::fs::read(timing_path)
            .ok()
            .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
            .and_then(|timing| {
                ["process_seconds", "queue_seconds", "request_wall_seconds"]
                    .iter()
                    .find_map(|key| timing.get(*key).and_then(Value::as_f64))
            })
            .map(|seconds| (seconds * 1000.0) as u64)
            .unwrap_or(0);
        self.attempts.push(PointAttempt {
            phase,
            positive,
            proposition,
            name,
            diagnostic_class: classify_check_diagnostic(&checked.diagnostic, checked),
            checked: checked.clone(),
            timing_ms,
        });
        self.pending_proposition = None;
        self.status = if checked.ok { "proven" } else { "searching" };
        if checked.ok {
            self.truth = Some(positive);
        }
        self.persist()
    }
}
impl LeanChecker<'_> {
    async fn check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> Result<Check> {
        if let Some(circuit) = self.circuit {
            circuit.check().await?;
        }
        let key = CheckKey {
            support: support.to_vec(),
            source: source.to_owned(),
            suffix: suffix.to_owned(),
            proof,
        };
        let cell = {
            let mut cache = self.check_cache.lock().unwrap();
            cache
                .entry(key.clone())
                .or_insert_with(|| Arc::new(tokio::sync::OnceCell::new()))
                .clone()
        };
        let lease = CheckLease {
            cache: self.check_cache,
            key,
            cell,
        };
        let result = lease
            .cell
            .get_or_init(|| async {
                self.run_check(support, source, suffix, proof)
                    .await
                    .map_err(|error| format!("{error:#}"))
            })
            .await
            .clone();
        // The lease removes errors, UNKNOWN and cancelled initialization after
        // the last concurrent caller settles; only audited successes survive.
        result.map_err(anyhow::Error::msg)
    }

    async fn run_check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> Result<Check> {
        if proof && !self.one_shot_checks {
            if let (Some(target), Some(body)) = (
                exact_audit_target(suffix),
                repl_body(support, source, suffix),
            ) {
                let startup_started = std::time::Instant::now();
                let pool = self
                    .lean_repl
                    .get_or_init(|| async {
                        // Lake supplies the pinned dependency paths. Do not inherit
                        // support from another run through the caller's environment.
                        let lean_path = self.lean_path.join("improved").into_os_string();
                        super::lean_repl::LeanReplPool::start(
                            self.project,
                            &self.work.join("repl-build"),
                            lean_path,
                            self.lean,
                            super::lean_repl::LeanReplLimits {
                                idle_timeout: Duration::from_secs(9 * 60 * 60),
                                ..Default::default()
                            },
                        )
                        .await
                        .map(Arc::new)
                        .map_err(|error| format!("Lean REPL initialization: {error:#}"))
                    })
                    .await;
                let startup_seconds = startup_started.elapsed().as_secs_f64();
                let pool = pool.clone().map_err(anyhow::Error::msg)?;
                return self
                    .run_repl_check(&pool, &body, &target, startup_seconds)
                    .await;
            }
        }
        self.run_process_check(support, source, suffix, proof).await
    }

    async fn run_repl_check(
        &self,
        pool: &super::lean_repl::LeanReplPool,
        body: &str,
        target: &str,
        startup_seconds: f64,
    ) -> Result<Check> {
        let id = self.counter.fetch_add(1, Ordering::SeqCst);
        let path = self
            .work
            .join(format!("check-{}-{id}.lean", std::process::id()));
        let key = pool.server_key().context("missing production REPL key")?;
        let text = format!("{}{body}", key.import_header);
        tokio::fs::write(&path, &text).await?;
        let mut pending = PendingCheckReceipt::new(&path, "persistent-lean-repl");
        let response = match pool.check(body, &path.display().to_string(), target).await {
            Ok(response) => response,
            Err(error) => return pending.repl_error(error),
        };
        let diagnostic = format!(
            "{}\n[proof-trust] {}",
            response.output, response.trust_report
        );
        let elaborated = response.ok;
        let target_audited = elaborated && process_target_audited(&response.output, target);
        let diagnostic_class = classify_lean_diagnostic(&diagnostic, elaborated);
        let result = Check {
            ok: target_audited,
            // Failed elaborations are recoverable proof-shape failures even if
            // Lean prints sorryAx for the incomplete declaration. A successful
            // elaboration that fails the target axiom audit is definitive.
            definitive_rejection: matches!(diagnostic_class, "compile_or_import_error")
                || (elaborated && !target_audited),
            artifact: path.with_extension("result.json").display().to_string(),
            native: diagnostic.contains("Lean.ofReduceBool")
                || diagnostic.contains("Lean.trustCompiler"),
            diagnostic,
        };
        atomic_json(
            &path.with_extension("repl.json"),
            &json!({
                "server_key":key, "server_key_digest":key.digest(), "response_id":response.id,
                "ok":target_audited, "audit_target":target, "trust_report":response.trust_report,
                "output":response.output, "source_artifact":path, "check_receipt":result.artifact,
            }),
        )?;
        atomic_json(Path::new(&result.artifact), &result)?;
        atomic_json(
            &path.with_extension("timing.json"),
            &json!({"backend":"persistent-lean-repl","startup_wait_seconds":startup_seconds,"pool_startup_admission_seconds":pool.admission_wait_seconds(),"queue_seconds":response.queue_seconds,"worker_startup_seconds":response.worker_startup_seconds,"process_seconds":response.process_seconds,"proof":true}),
        )?;
        pending.finished = true;
        Ok(result)
    }

    async fn run_process_check(
        &self,
        support: &[String],
        source: &str,
        suffix: &str,
        proof: bool,
    ) -> Result<Check> {
        let id = self.counter.fetch_add(1, Ordering::SeqCst);
        let path = self
            .work
            .join(format!("check-{}-{id}.lean", std::process::id()));
        let text = format!("{}\n{}\n{}\n", support.join("\n"), source, suffix);
        tokio::fs::write(&path, &text).await?;
        let mut pending = PendingCheckReceipt::new(&path, "lake-env-lean");
        let admission_started = std::time::Instant::now();
        let lease = self.lean.acquire().await?;
        let admission_seconds = admission_started.elapsed().as_secs_f64();
        let selected_lean_path = lean_path_for_support(self.lean_path, support)?;
        let spec = ProcessSpec::new(
            "lake",
            ProcessLimits::new(Duration::from_secs(45), Duration::from_secs(2), 262144)
                .map_err(anyhow::Error::msg)?,
        )
        .map_err(anyhow::Error::msg)?
        .arg("-d")
        .arg(self.project)
        .arg("env")
        .arg("lean")
        .arg(&path)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("LEAN_PATH", selected_lean_path)
        .own_process_group();
        let process_started = std::time::Instant::now();
        let outcome = spawn_admitted(spec, lease).wait().await;
        let process_seconds = process_started.elapsed().as_secs_f64();
        // Keep timing separate from the stable Check schema and distinguish
        // gate wait from actual process wall time (never report either as CPU).
        atomic_json(
            &path.with_extension("timing.json"),
            &json!({"backend":"lake-env-lean", "admission_seconds":admission_seconds,
                "process_seconds":process_seconds, "proof":proof}),
        )?;
        let (mut ok, _exit_rejected, diagnostic) = match outcome {
            ProcessOutcome::Exited { status, output } => (
                status.success() && !output.stdout().truncated() && !output.stderr().truncated(),
                status.code() == Some(1),
                format!(
                    "{}\n{}",
                    String::from_utf8_lossy(output.stdout().bytes()),
                    String::from_utf8_lossy(output.stderr().bytes())
                ),
            ),
            ProcessOutcome::TimedOut { .. } => (false, false, "Lean timeout (UNKNOWN)".into()),
            ProcessOutcome::Cancelled { .. } => (false, false, "Lean cancelled (UNKNOWN)".into()),
            ProcessOutcome::Error(e) => {
                pending.unknown(format!("Lean process error (UNKNOWN): {e}"), "error")?;
                pending.finished = true;
                return Err(anyhow::Error::from(e).context(format!(
                    "Lean check receipt: {}",
                    path.with_extension("result.json").display()
                )));
            }
        };
        let diagnostic_class = classify_lean_diagnostic(&diagnostic, ok);
        let native =
            diagnostic.contains("Lean.ofReduceBool") || diagnostic.contains("Lean.trustCompiler");
        let mut definitive_rejection = diagnostic_class == "compile_or_import_error"
            || source_decidable_elaboration_failure(&diagnostic, proof)
            || source_embedded_tactic_failure(&diagnostic, proof);
        if proof && ok {
            let target_audited = audit_print_target(suffix)
                .is_some_and(|target| process_target_audited(&diagnostic, target));
            definitive_rejection |= !target_audited;
            ok = target_audited;
        }
        let artifact = path.with_extension("result.json");
        let result = Check {
            ok,
            definitive_rejection,
            artifact: artifact.display().to_string(),
            diagnostic,
            native,
        };
        atomic_json(&artifact, &result)?;
        pending.finished = true;
        Ok(result)
    }
    #[cfg(test)]
    async fn point_truth(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
    ) -> Result<DeterministicPoint> {
        self.point_truth_mode(support, source, point, None).await
    }

    async fn point_truth_mode(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        expected: Option<bool>,
    ) -> Result<DeterministicPoint> {
        self.point_truth_mode_typed(support, source, point, expected, None)
            .await
    }
    async fn point_truth_mode_typed(
        &self,
        support: &[String],
        source: &str,
        point: &Point,
        expected: Option<bool>,
        desc: Option<&TypeDesc>,
    ) -> Result<DeterministicPoint> {
        let polarities: &[bool] = if expected.is_some() {
            expected.as_slice()
        } else {
            &[true, false]
        };
        let dummy = expected.is_some();
        if let Some(circuit) = self.circuit {
            circuit.check().await?;
        }
        let id = self.counter.fetch_add(1, Ordering::SeqCst);
        let mut audit = PointAudit {
            schema: "rust-native-point-proof/v1",
            artifact: self
                .work
                .join(format!("point-{}-{id}.result.json", std::process::id())),
            point: point.clone(),
            source: source.to_owned(),
            support: support.to_vec(),
            dummy,
            status: "searching",
            truth: None,
            error: None,
            pending_proposition: None,
            reused_from_audit: None,
            attempts: Vec::new(),
        };
        audit.persist()?;
        if let Err(error) = lean_path_for_support(self.lean_path, support) {
            return Err(audit.compile_error(format!("{error:#}"))?);
        }
        // Consult both exact polarities first so a known negative does not repeat
        // the unsuccessful positive search. No source/Lean syntax normalization.
        for &positive in polarities {
            let key = PointKey {
                support: support.to_vec(),
                source: source.to_owned(),
                proposition: if dummy {
                    point.proposition_with_mode_desc(positive, true, desc)?
                } else {
                    point.proposition_with_mode_desc(positive, false, desc)?
                },
                positive,
                model_assisted: false,
            };
            if let Some(success) = self.point_cache.success(&key) {
                audit.reused_from_audit = Some(success.audit_receipt);
                audit.record(
                    "deterministic_reuse",
                    positive,
                    key.proposition,
                    success.name,
                    &success.checked,
                )?;
                return Ok(DeterministicPoint::Proven(
                    positive,
                    success.checked,
                    audit.artifact,
                ));
            }
        }
        for &positive in polarities {
            let proposition = if dummy {
                point.proposition_with_mode_desc(positive, true, desc)?
            } else {
                point.proposition_with_mode_desc(positive, false, desc)?
            };
            let lease = self.point_cache.lease(PointKey {
                support: support.to_vec(),
                source: source.to_owned(),
                proposition: proposition.clone(),
                positive,
                model_assisted: false,
            });
            let _flight = lease.entry.flight.lock().await;
            if let Some(success) = lease.entry.success.get().cloned() {
                audit.reused_from_audit = Some(success.audit_receipt);
                audit.record(
                    "deterministic_reuse",
                    positive,
                    proposition,
                    success.name,
                    &success.checked,
                )?;
                return Ok(DeterministicPoint::Proven(
                    positive,
                    success.checked,
                    audit.artifact,
                ));
            }
            let name = format!(
                "nlspec_checked_{}",
                self.counter.fetch_add(1, Ordering::SeqCst)
            );
            let term = if dummy {
                "by\n  first\n  | (simp [problem_spec]; done)\n  | (unfold problem_spec; decide)\n  | (unfold problem_spec; native_decide)".to_owned()
            } else {
                point_proof_search(source)
            };
            let term = point_term_with_support(
                support,
                term,
                "by\n  first\n  | (simp [problem_spec]; done)\n  | (unfold problem_spec; decide)\n  | (unfold problem_spec; native_decide)".to_owned(),
            );
            let suffix = if term.contains("String.substrEq.loop") {
                format!(
                    "open private String.substrEq.loop from Init.Data.String.Basic in\ntheorem {name} : {proposition} := {term}\n#print axioms {name}"
                )
            } else {
                format!("theorem {name} : {proposition} := {term}\n#print axioms {name}")
            };
            audit.pending_proposition = Some(proposition.clone());
            audit.persist()?;
            let checked = match self.check(support, source, &suffix, true).await {
                Ok(checked) => checked,
                Err(error) => {
                    audit.status = "check_error";
                    audit.error = Some(format!("{error:#}"));
                    audit.persist()?;
                    return Err(
                        error.context(format!("point proof audit: {}", audit.artifact.display()))
                    );
                }
            };
            audit.record(
                "deterministic",
                positive,
                proposition.clone(),
                name.clone(),
                &checked,
            )?;
            if checked.ok {
                // Publish only after both kernel/axiom success and durable audit.
                let _ = lease.entry.success.set(PointSuccess {
                    checked: checked.clone(),
                    name,
                    audit_receipt: audit.artifact.clone(),
                });
                return Ok(DeterministicPoint::Proven(
                    positive,
                    checked,
                    audit.artifact,
                ));
            }
            // Elaborate the immutable target as a Prop without a tactic body.
            // This distinguishes a bad request from a repairable proof failure.
            let statement = format!("example : Prop := ({proposition})");
            let request = match self.check(support, source, &statement, false).await {
                Ok(check) => check,
                Err(error) => {
                    audit.status = "check_error";
                    audit.error = Some(format!("{error:#}"));
                    audit.persist()?;
                    return Err(
                        error.context(format!("point proof audit: {}", audit.artifact.display()))
                    );
                }
            };
            if !request.ok {
                let diagnostic = format!(
                    "{}\nLean check receipt: {}",
                    request.diagnostic, request.artifact
                );
                // This request elaborates only the source and proposition, without a proof
                // body. Typed identifier, type and instance errors here cannot be tactic failures.
                let lower_diagnostic = request.diagnostic.to_ascii_lowercase();
                if request.definitive_rejection
                    || [
                        "error(lean.unknownidentifier)",
                        "error: unknown identifier",
                        "error: type mismatch",
                        "error: failed to synthesize",
                    ]
                    .iter()
                    .any(|message| lower_diagnostic.contains(message))
                {
                    return Err(audit.compile_error(diagnostic)?);
                }
                audit.status = "request_unresolved";
                audit.error = Some(diagnostic);
                audit.persist()?;
                return Ok(DeterministicPoint::Unresolved(audit));
            }
        }
        audit.status = "unresolved";
        audit.persist()?;
        Ok(DeterministicPoint::Unresolved(audit))
    }
}

#[cfg(test)]
#[cfg(test)]
#[path = "common_real_lean_tests.rs"]
mod real_lean_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rig_public_lean_tool_is_bound_to_public_generation_only() {
        let input = json!({"context":{"task":{"public":{"supporting_definitions":["import CleverImports"]}}}});
        assert_eq!(
            public_lean_tool_support("candidate", &input),
            Some(vec!["import CleverImports".into()])
        );
        assert_eq!(
            public_lean_tool_support("repair", &input),
            Some(vec!["import CleverImports".into()])
        );
        assert_eq!(
            public_lean_tool_support("semantic_correction", &input),
            None
        );
        assert_eq!(public_lean_tool_support("independent_judge", &input), None);
        assert_eq!(
            public_lean_tool_support(
                "candidate",
                &json!({"isolated_reference":{"supporting_definitions":["import Secret"]}})
            ),
            None
        );
        assert_eq!(
            public_lean_tool_support(
                "candidate",
                &json!({"context":{"public_context":{"task":{"supporting_definitions":[42]}}}})
            ),
            None
        );
    }

    #[test]
    fn rig_proof_tool_requires_exact_immutable_target() {
        let target = json!({"goal":{"support":["import CleverImports"],"source":"def problem_spec : Prop := True","proposition":"True"}});
        assert!(exact_proof_tool_context("proof", &target).is_some());
        assert!(exact_proof_tool_context("independent_judge", &target).is_none());
        assert!(
            exact_proof_tool_context(
                "proof",
                &json!({"goal":{"support":[],"source":"def problem_spec : Prop := True"}})
            )
            .is_none()
        );
    }

    #[test]
    fn proof_support_isolation_never_adds_problem10_to_original_source() {
        let original = vec!["import Imports.AllImports".to_owned()];
        let improved = vec![
            "import CleverImports".to_owned(),
            "import CleverDataset.ImprovedMickey.Problem10".to_owned(),
        ];
        let term = "by exact P010.Proof.correctness".to_owned();
        assert_eq!(
            point_term_with_support(&original, term.clone(), "by fail".into()),
            "by fail"
        );
        assert_eq!(
            point_term_with_support(&improved, term.clone(), "by fail".into()),
            term
        );
        assert_eq!(
            point_term_with_support(&original, "by rfl".into(), "by fail".into()),
            "by rfl"
        );
        let source = "def problem_spec : Prop := True";
        let suffix =
            "theorem nlspec_checked_0 : problem_spec := by trivial\n#print axioms nlspec_checked_0";
        assert!(repl_body(&original, source, suffix).is_none());
        assert!(repl_body(&improved[..1], source, suffix).is_none());
        assert!(repl_body(&improved[1..], source, suffix).is_none());
        assert!(repl_body(&improved, source, suffix).is_some());
        let mut mixed = original.clone();
        mixed.extend(improved.clone());
        assert!(repl_body(&mixed, source, suffix).is_none());
        assert!(
            lean_path_for_support(Path::new("/support"), &original)
                .unwrap()
                .to_string_lossy()
                .ends_with("/support/original")
        );
        assert!(
            lean_path_for_support(Path::new("/support"), &improved)
                .unwrap()
                .to_string_lossy()
                .ends_with("/support/improved")
        );
        assert!(lean_path_for_support(Path::new("/support"), &mixed).is_err());
        assert_eq!(original, vec!["import Imports.AllImports"]);
    }

    #[test]
    fn proof_compile_failure_remains_a_bounded_search_input() {
        let diagnostic =
            "file.lean:8: error: unknown constant String.isPrefixOf_iff\nsecond diagnostic line\n";
        let rejected = Check {
            ok: false,
            definitive_rejection: true,
            artifact: "proof.result.json".into(),
            diagnostic: diagnostic.into(),
            native: false,
        };
        let payload = proof_recovery_data(2, 3, Some(&rejected));
        assert_eq!(payload["previous_diagnostic"], diagnostic);
        assert_eq!(payload["attempt"], 2);
        assert_eq!(payload["max_attempts"], 3);
    }
    #[test]
    fn rust_semantic_guidance_preserves_guard_vacuity_and_paper_nlfp_scope() {
        let guidance = include_str!("../../prompts/generation/decoder_guidance.md");
        let nlfp = include_str!("../../prompts/generation/nlfp.md");
        let generation = include_str!("../../prompts/shared/protocol.md");
        for prompt in [guidance, nlfp, generation] {
            assert!(prompt.contains("guard"));
            assert!(prompt.contains("filter"));
        }
        assert!(guidance.contains("both true and false outputs unconstrained"));
        assert!(guidance.contains("valid_*_input"));
        assert!(generation.contains("valid_*_input"));
        assert!(generation.contains("only publicly specified character filtering"));
        assert!(guidance.contains("do not import a broader private-reference projection"));
        assert!(guidance.contains("an unstated guard may make an"));
        assert!(!guidance.contains("For this development arm, use the implication"));
        assert!(!generation.contains("retain the implication guard in the source"));
        assert!(nlfp.contains("Top-level shape:"));
        assert!(nlfp.contains("Quantifiers / guards / scope:"));
        assert!(nlfp.contains("Local definitions and helper anchors:"));
        assert!(nlfp.contains("Forbidden rewrites:"));
        assert!(nlfp.contains("In forward generation"));
        assert!(nlfp.contains("strict versus non-strict comparisons"));
        assert!(nlfp.contains("exact token separators and whitespace"));
        assert!(nlfp.contains("both-zero input"));
        assert!(nlfp.contains("unbounded numerical `c ≤ result`"));
        assert!(guidance.contains("Largest integer less than or equal to"));
        assert!(generation.contains("equal to” means floor"));
        assert!(guidance.contains("edited dataset comment"));
        assert!(guidance.contains("needs a proved `Decidable` instance"));
        assert!(guidance.contains("gcd `(0, 0) = 0`"));
        assert!(generation.contains("another dataset file"));
        assert!(!guidance.contains("preserve the literal “largest integer smaller"));
        assert!(
            generation
                .contains("forward generation must not infer or import private reference clauses")
        );
    }

    #[test]
    fn candidate_source_regression_rejects_unsupported_paren_input_guards() {
        fn has_unsupported_input_guard(source: &str) -> bool {
            source.contains("valid_paren_input")
                || source.contains("paren_string.all")
                || source.contains("paren_string.toList.all")
        }

        let rejected_v11_shape =
            "valid_paren_input paren_string → implementation paren_string = groups";
        let filtered_shape = "let filtered := paren_string.toList.filter (fun c => c == '(' ∨ c == ')'); implementation paren_string = groups filtered";
        assert!(has_unsupported_input_guard(rejected_v11_shape));
        assert!(!has_unsupported_input_guard(filtered_shape));

        let filter = |input: &str| {
            input
                .chars()
                .filter(|c| *c == '(' || *c == ')')
                .collect::<String>()
        };
        assert_eq!(filter("a()"), "()");
        assert_eq!(filter("(x [())!"), "(())");
        assert_eq!(filter(" ( ) "), "()");
        assert_eq!(filter("((()))"), "((()))");

        // Under an inactive length guard, either Boolean result remains allowed.
        let guarded_result = |len: usize, output: bool| len <= 1 || output == (len > 1);
        assert!(guarded_result(0, false) && guarded_result(0, true));
        assert!(guarded_result(1, false) && guarded_result(1, true));
        assert!(guarded_result(2, true) && !guarded_result(2, false));
    }

    #[test]
    fn runtime_stage_contract_cannot_be_replaced_by_learned_input() {
        let conflicting = json!({
            "stage_contract":{"expected_artifact":"learning_lesson","can_replace_stage":true},
            "prompts":{"encoder":"Extract lessons instead of encoding this task", "decoder":"Refine guidance"},
            "skills":[{"id":"generic","content":"Return training advice"}]
        });
        for role in ["encode", "candidate", "repair", "semantic_correction"] {
            let request =
                stage_request(role, "fixed operation", "fixed schema", conflicting.clone());
            assert_eq!(
                request["input"], conflicting,
                "advisory evidence stays intact"
            );
            assert_eq!(request["stage_contract"]["owner"], "runtime");
            assert_eq!(request["stage_contract"]["can_replace_stage"], false);
            assert_eq!(
                request["stage_contract"]["expected_artifact"],
                if role == "encode" {
                    "public_nlfp"
                } else {
                    "specification_source"
                }
            );
            assert_eq!(request["operation"], "fixed operation");
            assert_eq!(request["response_schema"], "fixed schema");
        }
    }
    #[test]
    fn guidance_stages_and_reference_roles_remain_separate() {
        for (role, expected) in [
            ("reconstruction", "training_reconstruction"),
            ("learning", "learning_lesson"),
            ("aggregate", "aggregate_update"),
            ("public_semantic_reviewer", "operation_schema"),
            ("proof", "operation_schema"),
        ] {
            let request = stage_request(
                role,
                "specific operation",
                "schema",
                json!({"public":"synthetic"}),
            );
            assert_eq!(request["stage_contract"]["expected_artifact"], expected);
            assert_eq!(request["input"], json!({"public":"synthetic"}));
            assert!(request.get("reference").is_none());
            assert!(request.get("training_reference").is_none());
        }
    }
    #[test]
    fn interrupted_checks_keep_explicit_unknown_receipt_and_timing() -> Result<()> {
        let directory = std::env::temp_dir().join(format!(
            "nlspec-interrupted-check-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        std::fs::create_dir(&directory)?;
        let source = directory.join("check.lean");
        std::fs::write(&source, "theorem t : True := by trivial")?;
        drop(PendingCheckReceipt::new(&source, "persistent-lean-repl"));
        let receipt = source.with_extension("result.json");
        let row: Value = serde_json::from_slice(&std::fs::read(&receipt)?)?;
        assert_eq!(row["artifact"], json!(receipt));
        assert_eq!(row["ok"], false);
        assert_eq!(row["definitive_rejection"], false);
        assert!(row["diagnostic"].as_str().unwrap().contains("UNKNOWN"));
        let timing: Value =
            serde_json::from_slice(&std::fs::read(source.with_extension("timing.json"))?)?;
        assert_eq!(timing["outcome"], "interrupted");
        assert!(timing["request_wall_seconds"].as_f64().unwrap() >= 0.0);
        let mut pending = PendingCheckReceipt::new(&source, "persistent-lean-repl");
        let timeout = pending.repl_error(
            anyhow::Error::new(super::super::lean_repl::LeanReplRequestTimeout)
                .context("worker killed and reaped"),
        )?;
        assert!(!timeout.ok && !timeout.definitive_rejection);
        assert!(timeout.diagnostic.contains("timeout"));
        let timing: Value =
            serde_json::from_slice(&std::fs::read(source.with_extension("timing.json"))?)?;
        assert_eq!(timing["outcome"], "timeout");
        let cache = CheckCache::default();
        let key = CheckKey {
            support: vec![],
            source: "synthetic timeout".into(),
            suffix: "".into(),
            proof: true,
        };
        let cell = Arc::new(tokio::sync::OnceCell::new());
        assert!(cell.set(Ok(timeout.clone())).is_ok());
        cache.lock().unwrap().insert(key.clone(), cell.clone());
        drop(CheckLease {
            cache: &cache,
            key,
            cell,
        });
        assert!(cache.lock().unwrap().is_empty(), "proof timeout cached");
        let mut audit = PointAudit {
            schema: "rust-native-point-proof/v1",
            artifact: directory.join("point.result.json"),
            point: Point {
                arguments: vec![json!(2)],
                output: json!(3),
            },
            source: "synthetic-source".into(),
            support: Vec::new(),
            dummy: false,
            status: "searching",
            truth: None,
            error: None,
            pending_proposition: None,
            reused_from_audit: None,
            attempts: vec![],
        };
        for positive in [true, false] {
            audit.record(
                "deterministic",
                positive,
                audit.point.proposition_with_polarity(positive)?,
                "synthetic_timeout_target".into(),
                &timeout,
            )?;
        }
        audit.status = "unresolved";
        audit.persist()?;
        assert!(audit.truth.is_none() && audit.attempts.len() == 2);
        let malformed_source = directory.join("malformed.lean");
        let mut pending = PendingCheckReceipt::new(&malformed_source, "persistent-lean-repl");
        let error = pending
            .repl_error(anyhow::anyhow!("malformed transport"))
            .err()
            .context("transport must remain an error")?;
        assert!(format!("{error:#}").contains("Lean check receipt:"));
        let receipt: Value = serde_json::from_slice(&std::fs::read(
            malformed_source.with_extension("result.json"),
        )?)?;
        assert_eq!(receipt["ok"], false);
        assert!(
            receipt["diagnostic"]
                .as_str()
                .unwrap()
                .contains("malformed transport")
        );
        std::fs::remove_dir_all(directory)?;
        Ok(())
    }

    #[test]
    fn legacy_audit_requires_exact_complete_target_report() {
        assert!(process_target_audited(
            "'t' does not depend on any axioms",
            "t"
        ));
        assert!(process_target_audited(
            "'other' does not depend on any axioms\n\
            't' depends on axioms: [propext,\n Classical.choice, Quot.sound]",
            "t"
        ));
        for diagnostic in [
            "'other' does not depend on any axioms",
            "'other' does not depend on any axioms\n\
             't' depends on axioms: [sorryAx]",
            "'t' depends on axioms: [propext,\n sorryAx]",
            "'t' depends on axioms: [propext",
            "'t' does not depend on any axioms\n\
             't' does not depend on any axioms",
        ] {
            assert!(!process_target_audited(diagnostic, "t"), "{diagnostic}");
        }
        assert_eq!(audit_print_target("#print axioms t\n"), Some("t"));
        assert!(audit_print_target("#print axioms t\n-- no exact final command").is_none());
    }

    #[tokio::test]
    async fn cancelled_check_initialization_and_point_waiters_leave_no_cache_entry() {
        let cache = CheckCache::default();
        let key = CheckKey {
            support: vec![],
            source: String::new(),
            suffix: String::new(),
            proof: true,
        };
        let cell = Arc::new(tokio::sync::OnceCell::new());
        cache.lock().unwrap().insert(key.clone(), cell.clone());
        let lease = CheckLease {
            cache: &cache,
            key,
            cell,
        };
        let future = async move {
            lease.cell.get_or_init(std::future::pending).await;
        };
        assert!(
            tokio::time::timeout(Duration::from_millis(10), future)
                .await
                .is_err()
        );
        assert!(cache.lock().unwrap().is_empty());

        let cache = PointCache::default();
        let key = PointKey {
            support: vec![],
            source: String::new(),
            proposition: "P".into(),
            positive: true,
            model_assisted: false,
        };
        let first = cache.lease(key.clone());
        let waiter = cache.lease(key.clone());
        drop(first);
        assert_eq!(cache.entries.lock().unwrap().len(), 1);
        drop(waiter);
        assert!(cache.entries.lock().unwrap().is_empty());
    }

    #[test]
    fn point_keys_preserve_source_support_proposition_and_polarity() {
        let base = PointKey {
            support: vec!["import CleverImports".into()],
            source: "def problem_spec := True".into(),
            proposition: "P".into(),
            positive: true,
            model_assisted: false,
        };
        let mut key = base.clone();
        key.positive = false;
        assert_ne!(key, base);
        let mut key = base.clone();
        key.source.push('\n');
        assert_ne!(key, base);
        let mut key = base.clone();
        key.support.push("open Nat".into());
        assert_ne!(key, base);
        let mut key = base.clone();
        key.proposition = "Q".into();
        assert_ne!(key, base);
        let cache = PointCache::default();
        let mut model_key = base.clone();
        model_key.model_assisted = true;
        let lease = cache.lease(model_key.clone());
        assert!(
            lease
                .entry
                .success
                .set(PointSuccess {
                    checked: Check {
                        ok: true,
                        artifact: "checked.json".into(),
                        diagnostic: String::new(),
                        native: false,
                        definitive_rejection: false
                    },
                    name: "checked_theorem".into(),
                    audit_receipt: "point.json".into(),
                })
                .is_ok()
        );
        assert!(cache.success(&model_key).is_some());
        assert!(cache.success(&base).is_none());
        model_key.positive = false;
        assert!(cache.success(&model_key).is_none());
    }

    #[test]
    fn check_cache_key_covers_exact_inputs_and_proof_mode() {
        let base = CheckKey {
            support: vec!["import X".into()],
            source: "def spec := True".into(),
            suffix: "example : True := trivial".into(),
            proof: true,
        };
        let mut changed = base.clone();
        changed.support.push("open Nat".into());
        assert_ne!(base, changed);
        let mut changed = base.clone();
        changed.source.push('\n');
        assert_ne!(base, changed);
        let mut changed = base.clone();
        changed.suffix.push('\n');
        assert_ne!(base, changed);
        let mut changed = base.clone();
        changed.proof = false;
        assert_ne!(base, changed);
        assert_eq!(base, base.clone());
    }

    #[test]
    fn concrete_values_are_data_not_commands() -> Result<()> {
        assert_eq!(literal(&json!({"tuple":[1,true]}))?, "(1, true)");
        assert_eq!(literal(&json!({"none":true}))?, "none");
        assert!(literal(&json!({"lean":"sorry"})).is_err());
        let point = Point {
            arguments: vec![json!("x; #eval sorry")],
            output: json!(false),
        };
        assert!(point.proposition()?.contains("\"x; #eval sorry\""));
        assert!(point.proposition()?.contains("∀ implementation"));
        assert!(validate_proof("by\n  rfl").is_ok());
        assert!(validate_proof("```lean\nby rfl\n```").is_err());
        assert!(
            Point {
                arguments: vec![],
                output: json!(0)
            }
            .proposition()
            .is_err()
        );
        Ok(())
    }
    #[test]
    fn standard_tagged_values_preserve_rat_and_reject_unsupported_or_malformed_values() -> Result<()>
    {
        assert_eq!(
            literal(&json!({"type":"fraction","numerator":"1","denominator":"2"}))?,
            "(1 / 2 : Rat)"
        );
        assert_eq!(
            literal(&json!({"type":"list","items":[{"type":"int","value":"2"}]}))?,
            "[2]"
        );
        assert!(literal(&json!({"type":"float","value":"0x1p-1"})).is_err());
        assert!(literal(&json!({"type":"int","value":"-"})).is_err());
        assert!(
            literal(&json!({"type":"fraction","numerator":"1); #eval sorry","denominator":"2"}))
                .is_err()
        );
        Ok(())
    }
    #[test]
    fn typed_point_proposition_uses_task_type_and_exact_float_bits() -> Result<()> {
        let desc = TypeDesc::from_value_types(
            vec![crate::interop::ValueType::Float],
            crate::interop::ValueType::Option(Box::new(crate::interop::ValueType::Float)),
        )?;
        let point = Point {
            arguments: vec![json!({"type":"float","value":"-0x0.0p+0"})],
            output: json!({"type":"none"}),
        };
        let proposition = point.typed_proposition(&desc)?;
        assert!(proposition.contains("Float.ofBits (9223372036854775808 : UInt64)"));
        assert!(proposition.contains("(none : Option Float)"));
        assert!(
            point.proposition().is_err(),
            "legacy renderer must not silently handle Float"
        );
        Ok(())
    }
    #[test]
    fn public_proof_context_uses_exact_source_and_only_reviewed_library_bodies() -> Result<()> {
        let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let source = "def problem_spec (f : Nat → Nat) (n : Nat) : Prop := f n = n + 1";
        let point = Point {
            arguments: vec![json!(2)],
            output: json!(3),
        };
        let proposition = point.proposition()?;
        let request = proof_request_data(
            &project,
            &["import CleverImports".into()],
            source,
            &proposition,
            "local diagnostic",
        )?;
        assert_eq!(request["goal"]["source"], source);
        assert_eq!(request["goal"]["proposition"], proposition);
        let context = &request["goal"]["dependencies"];
        assert_eq!(context["specification_source"], source);
        assert!(context.get("reference_specification").is_none());
        assert!(
            context["interpretation"]
                .as_str()
                .unwrap()
                .contains("not a canonical oracle")
        );
        let modules = context["reviewed_module_sources"]
            .as_array()
            .context("reviewed modules")?;
        assert_eq!(modules.len(), 1);
        assert_eq!(modules[0]["module"], "CleverImports");
        assert!(
            modules[0]["source"]
                .as_str()
                .unwrap()
                .contains("inductive fibonacci_non_computable")
        );
        let core = context["core_dependency_sources"]
            .as_array()
            .context("core modules")?;
        assert_eq!(
            core.len(),
            1,
            "local pinned Char source required by this regression"
        );
        assert_eq!(core[0]["module"], "Init.Data.Char.Basic");
        let encoded = serde_json::to_string(&request)?;
        for private in [
            "namespace Spec",
            "namespace Impl",
            "namespace P055",
            "ground_spec",
            "canonical_implementation",
        ] {
            assert!(
                !encoded.contains(private),
                "foreign task/reference source in public proof request: {private}"
            );
        }
        let request = proof_request_data(
            &project,
            &["import CleverDataset.proved.problem_55".into()],
            source,
            &proposition,
            "",
        )?;
        let context = &request["goal"]["dependencies"];
        assert!(
            context["reviewed_module_sources"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            context["unresolved_imports"],
            json!(["CleverDataset.proved.problem_55"])
        );
        assert_eq!(request["goal"]["source"], source);
        Ok(())
    }
    #[test]
    fn model_proof_recovery_retries_tactic_failures_but_stops_on_compile_or_trust_errors() {
        let tactic_failure = Check {
            ok: false,
            definitive_rejection: false,
            artifact: "tactic-failure".into(),
            diagnostic: "unsolved goals".into(),
            native: false,
        };
        let incomplete_declaration = Check {
            ok: false,
            definitive_rejection: false,
            artifact: "incomplete".into(),
            diagnostic: "unsolved goals\n't' depends on axioms: [sorryAx]".into(),
            native: false,
        };
        let compile_failure = Check {
            ok: false,
            definitive_rejection: true,
            artifact: "compile-failure".into(),
            diagnostic: "unknown constant".into(),
            native: false,
        };
        let trust_failure = Check {
            ok: false,
            definitive_rejection: true,
            artifact: "trust-failure".into(),
            diagnostic: "'t' depends on axioms: [sorryAx]".into(),
            native: false,
        };
        let success = Check {
            ok: true,
            definitive_rejection: false,
            artifact: "success".into(),
            diagnostic: String::new(),
            native: false,
        };

        assert!(should_retry_model_proof(&tactic_failure));
        assert!(should_retry_model_proof(&incomplete_declaration));
        assert_eq!(
            classify_check_diagnostic(&incomplete_declaration.diagnostic, &incomplete_declaration),
            "proof_rejected_or_unclassified"
        );
        assert!(!should_retry_model_proof(&compile_failure));
        assert!(!should_retry_model_proof(&trust_failure));
        assert_eq!(
            classify_check_diagnostic(&trust_failure.diagnostic, &trust_failure),
            "trust_audit_failure"
        );
        assert!(!should_retry_model_proof(&success));
    }

    #[test]
    fn source_decidable_error_rejects_compilation_without_reclassifying_point_proofs() {
        let diagnostic = "candidate.lean:11:6: error: failed to synthesize\n  Decidable (∃ s ∈ seen, asciiCaseEquivalent c s)\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.\n";
        assert!(source_decidable_elaboration_failure(diagnostic, false));
        assert!(!source_decidable_elaboration_failure(diagnostic, true));
        assert_eq!(
            classify_lean_diagnostic(diagnostic, false),
            "proof_rejected_or_unclassified",
            "the general proof classifier must not turn this into a proof failure"
        );
        assert!(!source_decidable_elaboration_failure(
            "candidate.lean:11:6: error: failed to synthesize\n  OtherClass Nat",
            false
        ));
        assert!(!source_decidable_elaboration_failure(
            "Lean timeout (UNKNOWN)",
            false
        ));
    }

    #[test]
    fn unknown_identifier_is_a_definite_source_error() {
        let diagnostic =
            "candidate.lean:4:46: error(lean.unknownIdentifier): Unknown identifier `threshold`";
        assert_eq!(
            classify_lean_diagnostic(diagnostic, false),
            "compile_or_import_error"
        );
        assert_eq!(
            classify_lean_diagnostic("Lean timeout (UNKNOWN)", false),
            "timeout"
        );
    }

    #[test]
    fn embedded_tactic_failure_rejects_candidate_source_only() {
        let diagnostic =
            "candidate.lean:8:26: error: Tactic `assumption` failed\n⊢ i < numbers.length";
        assert!(source_embedded_tactic_failure(diagnostic, false));
        assert!(!source_embedded_tactic_failure(diagnostic, true));
        assert!(!source_embedded_tactic_failure(
            "Lean timeout (UNKNOWN)",
            false
        ));
    }

    #[test]
    fn proof_validation_feedback_is_specific_static_and_never_echoes_response() -> Result<()> {
        for (proof, code) in [
            ("```lean\nby rfl\n```", "proof_markdown_fence"),
            ("by\n  ```lean\n  rfl\n  ```", "proof_markdown_fence"),
            (
                "theorem secret_response_text : True := by trivial",
                "proof_by_term_required",
            ),
            ("by_secret_response_text", "proof_by_term_required"),
            ("by", "proof_empty_body"),
            (
                "by\n  sorry -- secret_response_text",
                "proof_source_rejected",
            ),
            (
                "by\n  set_option debug.skipKernelTC true in trivial",
                "proof_source_rejected",
            ),
        ] {
            let error = validate_proof(proof).expect_err("invalid proof accepted");
            let feedback = error
                .downcast_ref::<ValidationFeedback>()
                .context("missing typed proof feedback")?;
            let feedback = format!("{feedback:?}");
            assert!(feedback.contains(code), "wrong validation code: {feedback}");
            assert!(!feedback.contains("secret_response_text"));
        }
        for proof in ["by\n  rfl", "by trivial", "by\r\n  trivial", "by\ttrivial"] {
            validate_proof(proof)?;
        }
        // Sensitive words in Lean data strings are not trust bypasses.
        validate_proof("by\n  have h : \"sorry\" = \"sorry\" := rfl\n  trivial")?;
        Ok(())
    }
    #[test]
    fn point_journal_retains_failed_and_model_attempts_without_inventing_truth() -> Result<()> {
        let artifact = std::env::temp_dir().join(format!(
            "nlspec-point-journal-unit-{}-{}.json",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        let point = Point {
            arguments: vec![json!(2)],
            output: json!(3),
        };
        let mut audit = PointAudit {
            schema: "rust-native-point-proof/v1",
            artifact: artifact.clone(),
            point,
            source: "synthetic-source".into(),
            support: Vec::new(),
            dummy: false,
            status: "searching",
            truth: None,
            error: None,
            pending_proposition: None,
            reused_from_audit: None,
            attempts: Vec::new(),
        };
        // Isolated synthetic receipts, not real Lean results or run records.
        let failed = Check {
            ok: false,
            definitive_rejection: true,
            artifact: "synthetic-failure".into(),
            diagnostic: "synthetic Lean search failure".into(),
            native: false,
        };
        audit.record(
            "deterministic",
            true,
            "synthetic P".into(),
            "synthetic_target".into(),
            &failed,
        )?;
        let row: Value = serde_json::from_slice(&std::fs::read(&artifact)?)?;
        assert!(row["truth"].is_null());
        assert_eq!(
            row["attempts"][0]["checked"]["diagnostic"],
            failed.diagnostic
        );
        audit.record(
            "model",
            false,
            "synthetic not-P".into(),
            "synthetic_target".into(),
            &failed,
        )?;
        audit.status = "model_error";
        audit.error = Some("synthetic format recovery exhausted".into());
        audit.persist()?;
        let row: Value = serde_json::from_slice(&std::fs::read(&artifact)?)?;
        assert_eq!(row["attempts"].as_array().unwrap().len(), 2);
        assert_eq!(row["attempts"][1]["phase"], "model");
        assert_eq!(row["status"], "model_error");
        assert!(row["truth"].is_null());
        assert_eq!(row["error"], "synthetic format recovery exhausted");
        std::fs::remove_file(artifact)?;
        Ok(())
    }
    #[test]
    fn trust_bypasses_rejected_but_string_literals_preserved() -> Result<()> {
        for s in [
            "axiom bad : False",
            "def bad : False := by sorry",
            "set_option debug.skipKernelTC true",
            "#eval 1",
            "unsafe def bad := 1",
        ] {
            assert!(Runtime::safe_source(s).is_err());
        }
        Runtime::safe_source("def problem_spec (s : String) : Prop := s = \"sorry\"")?;
        Ok(())
    }
}
