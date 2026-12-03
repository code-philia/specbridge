//! Explicit development continuation of typed real Bridge method outputs.
//!
//! Integration must copy the parent's `lean-work/public-semantic-audit`, review,
//! and admission sidecars into the child's corresponding work tree BEFORE any
//! reused decode/repair output is consumed. Receipt paths remain references to
//! immutable parent evidence. This is not a cold run or an accuracy measurement.
//! Use a fresh diagnostic root and a fresh Controller store: committed controller
//! artifacts otherwise bypass method calls (and therefore rerun selectors).
//! frozen upstream may cross an adapter revision ONLY with explicit parent plus
//! rerun selector; exact original bindings and both revisions remain recorded.
//! All other configuration and arguments (including phase) remain exact.
//! Rerun ordering is method admission order, including concurrent calls: calls
//! already admitted before the selector are upstream; every later admission is
//! forced fresh. Run with task concurrency one for a serial development trace.
use super::bridge;
use crate::method::{
    domain::{NonEmpty, PublicTask},
    workflow::*,
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs::{self, OpenOptions},
    future::Future,
    io::Write,
    path::PathBuf,
    sync::Mutex,
};

const SCHEMA: &str = "rust-native-bridge-stagewise/v1";

/// Owns the real production adapter; both capability identities are delegated.
pub struct StagewiseAdapter {
    pub inner: bridge::BridgeAdapter,
    checkpoints: Checkpoints,
}
impl StagewiseAdapter {
    pub fn new(
        inner: bridge::BridgeAdapter,
        output: PathBuf,
        parent: Option<PathBuf>,
        rerun_from: Option<String>,
    ) -> Result<Self> {
        Ok(Self {
            inner,
            checkpoints: Checkpoints::new(output, parent, rerun_from)?,
        })
    }
    /// Returns a JSON object with counts, per-call actions, lineage, selector
    /// match state and the frozen-upstream policy. Does not mark completion.
    pub fn summary(&self) -> Value {
        self.checkpoints.summary()
    }
    /// Returns the same JSON object after durable finalization. Errors for an
    /// unmatched selector, outstanding/interrupted calls, or persistence failure.
    pub fn finish(&self) -> Result<Value> {
        self.checkpoints.finish()
    }
    async fn call<T, F>(
        &self,
        role: &str,
        scope: Scope<'_>,
        task: &str,
        args: Value,
        operation: F,
    ) -> Result<T>
    where
        T: Serialize + DeserializeOwned,
        F: Future<Output = Result<T>> + Send,
    {
        let input = public_input(
            &json!({"role":role,"scope":{"config":scope.config,"fold":scope.fold,"round":scope.round},
            "backend_identity":Backend::identity(&self.inner),"evaluator_identity":Evaluator::identity(&self.inner),"args":args}),
        );
        self.checkpoints
            .call(role, task, scope.fold, scope.round, input, operation)
            .await
    }
}

// Bind full authorized feedback/records by hash, without copying evaluator
// rationale into the input journal. Typed outputs remain in their own role.
fn public_input(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .map(|(key, value)| {
                    let projected = if matches!(key.as_str(), "feedback" | "records" | "fixed") {
                        json!({"authorized_input_sha256":hash(value)})
                    } else {
                        public_input(value)
                    };
                    (key.clone(), projected)
                })
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(public_input).collect()),
        other => other.clone(),
    }
}
fn public_metadata(value: &Value) -> Value {
    fn collect(value: &Value, path: &str, found: &mut BTreeMap<String, Value>) {
        match value {
            Value::Object(map) => {
                for (key, value) in map {
                    let path = format!("{path}/{key}");
                    if matches!(key.as_str(), "prompts" | "skills") {
                        found.insert(path.clone(), json!({"sha256":hash(value)}));
                        if key == "prompts" {
                            for name in ["encoder", "generator", "decoder"] {
                                if let Some(prompt) = value.get(name) {
                                    found.insert(
                                        format!("{path}/{name}"),
                                        json!({"sha256":hash(prompt)}),
                                    );
                                }
                            }
                        }
                    }
                    collect(value, &path, found);
                }
            }
            Value::Array(items) => {
                for (i, value) in items.iter().enumerate() {
                    collect(value, &format!("{path}/{i}"), found);
                }
            }
            _ => {}
        }
    }
    let mut found = BTreeMap::new();
    collect(value, "", &mut found);
    json!(found)
}
fn canonical(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), canonical(v)))
                .collect::<BTreeMap<_, _>>()
                .into_iter()
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(canonical).collect()),
        other => other.clone(),
    }
}
fn hash(value: &Value) -> String {
    let bytes = serde_json::to_vec(&canonical(value)).expect("JSON Value serializes");
    ring::digest::digest(&ring::digest::SHA256, &bytes)
        .as_ref()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}
fn lookup_hash(input: &Value, freeze_revision: bool) -> String {
    let mut lookup = input.clone();
    if freeze_revision {
        let revision = lookup["scope"]["config"]["adapter_revision"].clone();
        if !revision.is_null() {
            lookup["scope"]["config"]["adapter_revision"] = json!("explicit-frozen-upstream");
            for identity in ["backend_identity", "evaluator_identity"] {
                if lookup[identity] == revision {
                    lookup[identity] = json!("explicit-frozen-upstream");
                }
            }
        }
    }
    hash(&lookup)
}
fn reference_hash(reference: &Reference) -> String {
    hash(
        &json!({"revision":reference.revision(),"formal_spec":reference.formal_spec(),"canonical_python":reference.canonical_python()}),
    )
}
fn slug(text: &str) -> String {
    // Percent encoding is reversible; arbitrary task IDs cannot traverse paths.
    text.bytes()
        .map(|b| {
            if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
                (b as char).to_string()
            } else {
                format!("%{b:02X}")
            }
        })
        .collect()
}
fn key(role: &str, task: &str, fold: usize, round: usize, fingerprint: &str) -> String {
    format!(
        "{role}--{}--fold-{fold}--round-{round}--{}",
        slug(task),
        &fingerprint[..16]
    )
}
fn valid_role(role: &str) -> bool {
    matches!(
        role,
        "reconstruct"
            | "select_skills"
            | "encode"
            | "decode"
            | "training_tests"
            | "alignment"
            | "compile"
            | "computable_feedback"
            | "canonical_feedback"
            | "learn"
            | "aggregate"
            | "direct"
            | "repair"
            | "public_test_feedback"
            | "prepare_fixed"
            | "evaluate_alignment"
            | "evaluate_computable"
            | "evaluate_proof"
    )
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Checkpoint {
    schema: String,
    key: String,
    role: String,
    task: String,
    fold: usize,
    round: usize,
    input_fingerprint: String,
    input: Value,
    input_metadata: Value,
    output_metadata: Value,
    status: String,
    action: String,
    call: usize,
    output: Option<Value>,
    output_hash: Option<String>,
    /// Hash of the preceding durable journal event, linking the complete
    /// admission/completion history transitively without quadratic snapshots.
    upstream_lineage: Option<String>,
    reused_from: Option<Value>,
    error: Option<String>,
    record_hash: String,
}
impl Checkpoint {
    fn seal(&mut self) -> Result<()> {
        self.record_hash.clear();
        self.record_hash = hash(&serde_json::to_value(&*self)?);
        Ok(())
    }
    fn validate(&self) -> Result<()> {
        ensure!(
            self.schema == SCHEMA && valid_role(&self.role),
            "parent checkpoint schema/role mismatch"
        );
        ensure!(
            self.input["role"] == self.role,
            "parent input role mismatch"
        );
        ensure!(
            self.input["scope"]["fold"] == self.fold && self.input["scope"]["round"] == self.round,
            "parent scope mismatch"
        );
        ensure!(
            hash(&self.input) == self.input_fingerprint,
            "parent input fingerprint mismatch"
        );
        ensure!(
            self.key
                == key(
                    &self.role,
                    &self.task,
                    self.fold,
                    self.round,
                    &self.input_fingerprint
                ),
            "parent stage key mismatch"
        );
        ensure!(
            matches!(
                self.status.as_str(),
                "started" | "completed" | "failed" | "interrupted_unknown"
            ),
            "parent status invalid"
        );
        if self.status == "completed" {
            let output = self
                .output
                .as_ref()
                .context("parent completed output missing")?;
            ensure!(
                self.output_hash.as_deref() == Some(hash(output).as_str()),
                "parent output hash mismatch"
            );
        }
        let mut copy = self.clone();
        copy.seal()?;
        ensure!(
            copy.record_hash == self.record_hash,
            "parent record hash mismatch"
        );
        Ok(())
    }
}
#[derive(Default)]
struct State {
    calls: usize,
    pending: usize,
    interrupted: usize,
    completed: usize,
    failed: usize,
    reused: usize,
    forced: usize,
    matched: bool,
    finished: bool,
    poisoned: bool,
    tail: Option<String>,
    actions: Vec<Value>,
    occurrences: BTreeMap<String, usize>,
}
struct Checkpoints {
    root: PathBuf,
    parent: Option<PathBuf>,
    inherited: BTreeMap<String, Vec<Checkpoint>>,
    selector: Option<String>,
    state: Mutex<State>,
}
struct PendingCall<'a> {
    owner: &'a Checkpoints,
    record: Option<Checkpoint>,
}
impl Drop for PendingCall<'_> {
    fn drop(&mut self) {
        let Some(mut record) = self.record.take() else {
            return;
        };
        let Ok(mut state) = self.owner.state.lock() else {
            return;
        };
        state.pending -= 1;
        state.interrupted += 1;
        record.status = "interrupted_unknown".into();
        record.upstream_lineage = state.tail.clone();
        // The underlying paid request's eventual outcome and usage are unknown.
        // The adapter's own accounting remains authoritative for those details.
        let _ = self.owner.persist(&mut state, &mut record);
        state.actions.push(json!({"key":record.key,"role":record.role,"call":record.call,
            "action":record.action,"status":record.status,"input_fingerprint":record.input_fingerprint,
            "input_metadata":record.input_metadata,"output_metadata":record.output_metadata,
            "output_hash":null,"reused_from":record.reused_from}));
    }
}
impl Checkpoints {
    fn new(output: PathBuf, parent: Option<PathBuf>, selector: Option<String>) -> Result<Self> {
        ensure!(
            selector.as_ref().is_none_or(|s| !s.trim().is_empty()),
            "empty rerun selector"
        );
        let mut inherited = BTreeMap::<String, Vec<Checkpoint>>::new();
        if let Some(parent) = &parent {
            let directory = parent.join("stage-checkpoints");
            // A supplied parent must exist. Validate all records, even failed ones:
            // corrupt parent data must never silently become a cache miss.
            for entry in fs::read_dir(&directory)
                .with_context(|| format!("parent checkpoints: {}", directory.display()))?
            {
                let path = entry?.path();
                if path.extension().is_none_or(|ext| ext != "json") {
                    continue;
                }
                let record: Checkpoint = serde_json::from_slice(&fs::read(&path)?)
                    .with_context(|| format!("malformed parent checkpoint: {}", path.display()))?;
                record
                    .validate()
                    .with_context(|| format!("invalid parent checkpoint: {}", path.display()))?;
                let fingerprint = lookup_hash(&record.input, selector.is_some());
                inherited.entry(fingerprint).or_default().push(record);
            }
        }
        for records in inherited.values_mut() {
            records.sort_by_key(|record| record.call);
            ensure!(
                records.windows(2).all(|pair| pair[0].call != pair[1].call),
                "ambiguous parent checkpoint call"
            );
        }
        fs::create_dir_all(&output)?;
        let root = output.join("stage-checkpoints");
        fs::create_dir(&root).context("stage-checkpoints must be a fresh directory")?;
        Ok(Self {
            root,
            parent,
            inherited,
            selector,
            state: Mutex::new(State::default()),
        })
    }
    fn persist(&self, state: &mut State, record: &mut Checkpoint) -> Result<()> {
        let result = (|| {
            record.seal()?;
            let path = self
                .root
                .join(format!("{}--call-{:08}.json", record.key, record.call));
            crate::runtime::circuit::atomic_json(&path, record)?;
            let mut journal = OpenOptions::new()
                .create(true)
                .append(true)
                .open(self.root.join("journal.jsonl"))?;
            // Public journal contains bindings and hashes only. Full authorized
            // feedback/evaluation outputs live in the role-specific typed file.
            let mut event = serde_json::to_value(&record)?;
            event
                .as_object_mut()
                .expect("checkpoint object")
                .remove("output");
            event["typed_checkpoint"] = json!(path);
            serde_json::to_writer(&mut journal, &event)?;
            journal.write_all(b"\n")?;
            journal.sync_all()?;
            state.tail = Some(record.record_hash.clone());
            Ok(())
        })();
        if result.is_err() {
            state.poisoned = true;
        }
        result
    }
    #[allow(clippy::too_many_arguments)]
    async fn call<T, F>(
        &self,
        role: &str,
        task: &str,
        fold: usize,
        round: usize,
        input: Value,
        operation: F,
    ) -> Result<T>
    where
        T: Serialize + DeserializeOwned,
        F: Future<Output = Result<T>> + Send,
    {
        ensure!(valid_role(role), "invalid stage role");
        let fingerprint = hash(&input);
        let stage_key = key(role, task, fold, round, &fingerprint);
        let (record, cached) = {
            let mut state = self.state.lock().expect("checkpoint state");
            ensure!(
                !state.finished && !state.poisoned,
                "checkpoint session finished or persistence failed"
            );
            let lookup = lookup_hash(&input, self.parent.is_some() && self.selector.is_some());
            let occurrence = state.occurrences.entry(lookup.clone()).or_default();
            let parent_record = self
                .inherited
                .get(&lookup)
                .and_then(|records| records.get(*occurrence));
            *occurrence += 1;
            if self.selector.as_ref().is_some_and(|s| {
                s == role || s == &stage_key || parent_record.is_some_and(|record| s == &record.key)
            }) {
                state.matched = true;
            }
            let forced = self.selector.is_some() && state.matched;
            let cached = if forced {
                None
            } else {
                parent_record.filter(|r| r.status == "completed")
            };
            // Validate typed deserialization BEFORE acknowledging reuse.
            let value = match cached
                .map(|r| serde_json::from_value::<T>(r.output.clone().expect("validated output")))
                .transpose()
            {
                Ok(value) => value,
                Err(error) => {
                    state.poisoned = true;
                    return Err(error).context("parent typed output mismatch");
                }
            };
            state.calls += 1;
            let mut record = Checkpoint { schema: SCHEMA.into(), key: stage_key, role:role.into(),task:task.into(),fold,round,
                input_fingerprint:fingerprint,input_metadata:public_metadata(&input),output_metadata:json!({}),input:input.clone(),status:"started".into(),action: if forced {"forced_downstream"} else if cached.is_some() {"reused"} else {"executed"}.into(),call:state.calls,
                output:None,output_hash:None,upstream_lineage:state.tail.clone(),
                reused_from:cached.map(|r|json!({"root":self.parent,"key":r.key,"call":r.call,"record_hash":r.record_hash,"output_hash":r.output_hash,"upstream_lineage":r.upstream_lineage,"reused_from":r.reused_from,
                    "parent_input_fingerprint":r.input_fingerprint,"parent_adapter_revision":r.input["scope"]["config"]["adapter_revision"],
                    "current_adapter_revision":input["scope"]["config"]["adapter_revision"],
                    "frozen_upstream_policy":self.selector.is_some()})),
                error:None,record_hash:String::new() };
            self.persist(&mut state, &mut record)?;
            state.pending += 1;
            if forced {
                state.forced += 1;
            }
            (record, value)
        };
        let mut pending = PendingCall {
            owner: self,
            record: Some(record),
        };
        let result = match cached {
            Some(value) => Ok(value),
            None => operation.await,
        };
        let mut record = pending.record.take().expect("pending checkpoint");
        let mut state = self.state.lock().expect("checkpoint state");
        state.pending -= 1;
        record.upstream_lineage = state.tail.clone();
        match &result {
            Ok(value) => {
                let output = match serde_json::to_value(value) {
                    Ok(output) => output,
                    Err(error) => {
                        state.poisoned = true;
                        return Err(error.into());
                    }
                };
                // Operational failures represented as Evidence are still failures;
                // negative semantic evidence and UNKNOWN remain legitimate outputs.
                let infrastructure =
                    output.get("status").and_then(Value::as_str) == Some("infrastructure_error");
                record.status = if infrastructure {
                    "failed"
                } else {
                    "completed"
                }
                .into();
                record.output_metadata = public_metadata(&output);
                record.output_hash = Some(hash(&output));
                record.output = Some(output);
                if infrastructure {
                    state.failed += 1;
                } else {
                    state.completed += 1;
                }
                if record.action == "reused" {
                    state.reused += 1;
                }
            }
            Err(_) => {
                record.status = "failed".into();
                // Error strings from trusted reference methods may quote private
                // source. Only a digest enters the checkpoint journal.
                record.error = Some(hash(&json!(format!(
                    "{:#}",
                    result.as_ref().err().expect("error")
                ))));
                state.failed += 1;
            }
        }
        self.persist(&mut state, &mut record)?;
        state.actions.push(json!({"key":record.key,"role":role,"call":record.call,"action":record.action,"status":record.status,"input_fingerprint":record.input_fingerprint,"input_metadata":record.input_metadata,"output_metadata":record.output_metadata,"output_hash":record.output_hash,"reused_from":record.reused_from}));
        result
    }
    fn summary(&self) -> Value {
        let state = self.state.lock().expect("checkpoint state");
        json!({"schema":SCHEMA,"checkpoint_root":self.root,"parent":self.parent,"rerun_from":self.selector,
            "rerun_selector_matched":state.matched,"finished":state.finished,"persistence_failed":state.poisoned,
            "counts":{"calls":state.calls,"pending":state.pending,"interrupted_unknown":state.interrupted,"completed":state.completed,"failed":state.failed,
                "reused":state.reused,"executed":state.calls-state.reused,"forced_downstream":state.forced},
            "actions":state.actions,"lineage_tail":state.tail,
            "interpretation":"development continuation of real prior outputs; not a fresh cold run or accuracy measurement",
            "frozen_upstream_policy": {"enabled":self.parent.is_some() && self.selector.is_some(),
                "normalization":"adapter_revision and identities equal to that revision only; all other semantics exact"},
            "requires_parent_public_provenance_sidecars":self.parent.is_some()})
    }
    fn finish(&self) -> Result<Value> {
        {
            let mut state = self.state.lock().expect("checkpoint state");
            ensure!(
                !state.poisoned && state.pending == 0 && state.interrupted == 0,
                "unfinished or failed checkpoint persistence"
            );
            ensure!(
                self.selector.is_none() || state.matched,
                "rerun selector never matched"
            );
            state.finished = true;
        }
        let summary = self.summary();
        if let Err(error) = crate::runtime::circuit::atomic_json(
            &self.root.join("../stagewise-summary.json"),
            &summary,
        ) {
            let mut state = self.state.lock().expect("checkpoint state");
            state.finished = false;
            state.poisoned = true;
            return Err(error);
        }
        Ok(summary)
    }
}

impl Backend for StagewiseAdapter {
    fn identity(&self) -> &str {
        Backend::identity(&self.inner)
    }
    fn retryable_task_error(&self, error: &anyhow::Error) -> bool {
        Backend::retryable_task_error(&self.inner, error)
    }
    async fn reconstruct(
        &self,
        scope: Scope<'_>,
        input: ReconstructionInput<'_>,
    ) -> Result<NonEmpty> {
        self.call("reconstruct",scope,input.task.id(),json!({"task":input.task,"prompts":input.prompts,"reference_hash":hash(&json!(input.reference_spec))}),self.inner.reconstruct(scope,input)).await
    }
    async fn encode(&self, scope: Scope<'_>, input: GenerationInput<'_>) -> Result<NonEmpty> {
        self.call(
            "encode",
            scope,
            input.task.id(),
            json!(input),
            self.inner.encode(scope, input),
        )
        .await
    }
    async fn decode(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        prompts: &Prompts,
        nlfp: &NonEmpty,
    ) -> Result<NonEmpty> {
        self.decode_with_skills(
            scope,
            GenerationInput {
                task,
                prompts,
                skills: &[],
            },
            nlfp,
        )
        .await
    }
    async fn decode_with_skills(
        &self,
        scope: Scope<'_>,
        input: GenerationInput<'_>,
        nlfp: &NonEmpty,
    ) -> Result<NonEmpty> {
        self.call(
            "decode",
            scope,
            input.task.id(),
            json!({"generation":input,"nlfp":nlfp}),
            self.inner.decode_with_skills(scope, input, nlfp),
        )
        .await
    }
    async fn training_tests(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
    ) -> Result<Vec<TestCase>> {
        self.call(
            "training_tests",
            scope,
            task.id(),
            json!({"task":task,"candidate":candidate}),
            self.inner.training_tests(scope, task, candidate),
        )
        .await
    }
    async fn training_tests_with_canonical(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
        canonical_python: Option<&str>,
    ) -> Result<Vec<TestCase>> {
        self.call(
            "training_tests_with_canonical",
            scope,
            task.id(),
            json!({"task":task,"candidate":candidate,"canonical_sha256":hash(&json!(canonical_python))}),
            self.inner.training_tests_with_canonical(scope, task, candidate, canonical_python),
        ).await
    }
    async fn alignment(&self, scope: Scope<'_>, input: &AlignmentInput<'_>) -> Result<Evidence> {
        self.call("alignment",scope,input.task.id(),json!({"task":input.task,"candidate":input.candidate,"reference_hash":hash(&json!({"formal":input.reference_spec,"program":input.reference_program}))}),self.inner.alignment(scope,input)).await
    }
    async fn compile(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
    ) -> Result<Evidence> {
        self.call(
            "compile",
            scope,
            task.id(),
            json!({"task":task,"candidate":candidate}),
            self.inner.compile(scope, task, candidate),
        )
        .await
    }
    async fn computable_feedback(
        &self,
        scope: Scope<'_>,
        input: &ComputableInput<'_>,
    ) -> Result<Evidence> {
        self.call("computable_feedback",scope,input.task.id(),json!({"task":input.task,"candidate":input.candidate,"tests":input.tests,"reference_hash":hash(&json!(input.reference_spec))}),self.inner.computable_feedback(scope,input)).await
    }
    async fn canonical_feedback(
        &self,
        scope: Scope<'_>,
        input: &CanonicalInput<'_>,
    ) -> Result<Evidence> {
        self.call("canonical_feedback",scope,input.task.id(),json!({"task":input.task,"candidate":input.candidate,"reference_hash":hash(&json!(input.canonical_python))}),self.inner.canonical_feedback(scope,input)).await
    }
    async fn aggregate(
        &self,
        scope: Scope<'_>,
        phase: Phase,
        bundle: &Bundle,
        records: &[TrainingRecord],
    ) -> Result<Aggregate> {
        self.call(
            "aggregate",
            scope,
            "all-training",
            json!({"phase":phase,"bundle":bundle,"records":records}),
            self.inner.aggregate(scope, phase, bundle, records),
        )
        .await
    }
    async fn direct(&self, scope: Scope<'_>, input: DirectInput<'_>) -> Result<NonEmpty> {
        let args = json!({"task":input.task,"chain_of_thought":input.chain_of_thought,"examples":input.examples.iter().map(|e|json!({"task":e.task,"reference_hash":hash(&json!(e.spec))})).collect::<Vec<_>>()});
        self.call(
            "direct",
            scope,
            input.task.id(),
            args,
            self.inner.direct(scope, input),
        )
        .await
    }
    async fn repair(
        &self,
        scope: Scope<'_>,
        input: GenerationInput<'_>,
        candidate: &Candidate,
        feedback: &Feedback,
    ) -> Result<Candidate> {
        self.call(
            "repair",
            scope,
            input.task.id(),
            json!({"generation":input,"candidate":candidate,"feedback":feedback}),
            self.inner.repair(scope, input, candidate, feedback),
        )
        .await
    }
    async fn public_test_feedback(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
        tests: &[TestCase],
    ) -> Result<Evidence> {
        self.call(
            "public_test_feedback",
            scope,
            task.id(),
            json!({"task":task,"candidate":candidate,"tests":tests}),
            self.inner
                .public_test_feedback(scope, task, candidate, tests),
        )
        .await
    }
}
impl Evaluator for StagewiseAdapter {
    fn identity(&self) -> &str {
        Evaluator::identity(&self.inner)
    }
    fn retryable_task_error(&self, error: &anyhow::Error) -> bool {
        Evaluator::retryable_task_error(&self.inner, error)
    }
    async fn prepare_fixed(
        &self,
        config: &Config,
        task: &PublicTask,
        reference: &Reference,
        attempt: usize,
        previous_error: Option<&str>,
    ) -> Result<FixedInputs> {
        // No fold/round exists in this API; zero is the explicit preparation scope.
        self.call("prepare_fixed",Scope {config,fold:0,round:0},task.id(),json!({"task":task,"reference_hash":reference_hash(reference),"attempt":attempt,"previous_error_hash":previous_error.map(|e|hash(&json!(e)))}),self.inner.prepare_fixed(config,task,reference,attempt,previous_error)).await
    }
    async fn evaluate(
        &self,
        scope: Scope<'_>,
        channel: Channel,
        input: EvaluationInput<'_>,
    ) -> Result<Evidence> {
        let role = match channel {
            Channel::Alignment => "evaluate_alignment",
            Channel::Computable => "evaluate_computable",
            Channel::Proof => "evaluate_proof",
        };
        self.call(role,scope,input.task.id(),json!({"task":input.task,"reference_hash":reference_hash(input.reference),"candidate":input.candidate,"fixed":input.fixed,"channel":channel}),self.inner.evaluate(scope,channel,input)).await
    }
}

#[cfg(test)]
#[path = "bridge_stagewise_tests.rs"]
mod tests;
