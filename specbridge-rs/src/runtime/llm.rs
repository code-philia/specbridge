//! Native Rust OpenAI-compatible physical transport and physical accounting.
use crate::runtime::{
    circuit::{Circuit, atomic_json, now_ms},
    gate::MachineGate,
};
use anyhow::{Context, Result, bail, ensure};
use rig_agent::completion::PromptError;
use rig_core::error::ErrorKind;
use rig_core::providers::openai::{OpenAI, OpenAIConfig, Route};
use rig_http::http_client::{
    self as rig_http_client, Bytes, HttpClientExt, LazyBody, MultipartForm, Request,
    Response as RigHttpResponse, StreamingResponse,
};
use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};

#[path = "llm_availability.rs"]
mod availability;
use availability::Availability;
#[path = "llm_external_receipts.rs"]
mod external_receipts;
use external_receipts::ExternalReceipts;

#[derive(Clone)]
pub struct LlmClient {
    http: reqwest::Client,
    endpoint: String,
    secret: String,
    model: String,
    gate: MachineGate,
    circuit: Circuit,
    directory: PathBuf,
    external: ExternalReceipts,
    next: Arc<AtomicU64>,
    timeout: Duration,
    transport_backoff: [Duration; 3],
    availability: Availability,
    recover_rate_limits: bool,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum WireRoute {
    ChatCompletions,
    Responses,
}
/// Rig transport backed by the same physical request gate, circuit, and receipts
/// as the legacy direct JSON client. It accepts only this client's Responses URL.
#[derive(Clone)]
pub struct RigResponsesTransport {
    client: LlmClient,
    role: String,
}
#[derive(Serialize)]
struct Call {
    id: u64,
    role: String,
    api_route: &'static str,
    model_requested: String,
    model_reported: Option<String>,
    started_ms: u128,
    ended_ms: Option<u128>,
    status: String,
    http_status: Option<u16>,
    admission_wait_seconds: f64,
    availability_wait_seconds: f64,
    logical_request_id: String,
    request_bytes: usize,
    api_seconds: Option<f64>,
    input_tokens: Option<u64>,
    output_tokens: Option<u64>,
    cost: Option<f64>,
    diagnostic: Option<String>,
    /// Whitelisted I/O error kind only; never persist endpoint or error text.
    transport_cause: Option<&'static str>,
    format_attempt: Option<u8>,
    transport_attempt: u32,
    format_status: Option<String>,
    parse_diagnostic: Option<String>,
    response_bytes: Option<usize>,
    /// Complete model exchange for semantic recovery auditing only. This is
    /// deliberately limited to the recovery role and contains no auth headers
    /// or endpoint/credential data.
    semantic_recovery_request: Option<Value>,
    semantic_recovery_response: Option<String>,
}
fn environment(keys: &[&str]) -> Option<String> {
    keys.iter()
        .find_map(|key| std::env::var(key).ok().filter(|v| !v.trim().is_empty()))
}
impl LlmClient {
    pub fn rig_responses_client(&self, role: &str) -> OpenAI {
        let base_url = self
            .endpoint
            .strip_suffix("/chat/completions")
            .expect("validated model endpoint");
        OpenAIConfig::new(self.secret.clone())
            .with_base_url(base_url)
            .with_route(Route::Responses)
            .connect(self.rig_responses_transport(role))
    }
    pub fn model_id(&self) -> &str {
        &self.model
    }
    pub fn rig_responses_transport(&self, role: &str) -> RigResponsesTransport {
        RigResponsesTransport {
            client: self.clone(),
            role: role.to_owned(),
        }
    }
    /// Application-owned configuration loading. Credentials are never serialized.
    pub async fn from_environment(
        repository: &Path,
        output: &Path,
        model: &str,
        circuit: Circuit,
    ) -> Result<Self> {
        Self::from_environment_with_limit(repository, output, model, circuit, 32).await
    }
    /// Load application configuration and apply an optional stricter per-run cap.
    /// The shared user-wide kernel gate remains hard-capped at thirty-two.
    pub async fn from_environment_with_limit(
        repository: &Path,
        output: &Path,
        model: &str,
        circuit: Circuit,
        admission_limit: usize,
    ) -> Result<Self> {
        ensure!(
            (1..=32).contains(&admission_limit),
            "per-client LLM admission must be in 1..=32"
        );
        let _ = dotenvy::from_path(repository.join(".env"));
        let endpoint = environment(&["OPENAI_BASE", "OPENAI_BASE_URL", "GPT_INVOKER_API_HOST"])
            .context("model endpoint missing")?;
        let secret = environment(&["OPENAI_KEY", "OPENAI_API_KEY", "GPT_INVOKER_API_KEY"])
            .context("model credential missing")?;
        let url = reqwest::Url::parse(&endpoint).context("invalid model endpoint")?;
        ensure!(
            matches!(url.scheme(), "http" | "https")
                && url.username().is_empty()
                && url.password().is_none()
                && url.query().is_none()
                && url.fragment().is_none(),
            "endpoint must not contain credentials/query/fragment"
        );
        let endpoint = format!("{}/chat/completions", endpoint.trim_end_matches('/'));
        let directory = output.join("physical-calls");
        tokio::fs::create_dir_all(&directory).await?;
        let external = ExternalReceipts::open(repository, output)?;
        Ok(Self {
            http: reqwest::Client::builder()
                .redirect(reqwest::redirect::Policy::none())
                .retry(reqwest::retry::never())
                .build()?,
            endpoint,
            secret,
            model: model.to_owned(),
            gate: MachineGate::llm(Some(admission_limit)).await?,
            availability: Availability::new(&circuit),
            recover_rate_limits: false,
            circuit,
            directory,
            external,
            next: Arc::new(AtomicU64::new(0)),
            timeout: Duration::from_secs(300),
            transport_backoff: [
                Duration::from_millis(500),
                Duration::from_secs(1),
                Duration::from_secs(2),
            ],
        })
    }
    pub fn with_rate_limit_recovery(mut self, enabled: bool) -> Self {
        self.recover_rate_limits = enabled;
        self
    }
    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }
    pub async fn json<T: DeserializeOwned>(
        &self,
        role: &str,
        system: &str,
        input: &Value,
    ) -> Result<T> {
        self.json_validated(role, system, input, |_| Ok(())).await
    }
    /// Request and validate JSON with at most four logical format attempts.
    /// Each format attempt has its own bounded transport recovery.
    /// Every HTTP request remains an independently admitted and circuit-accounted call.
    pub async fn json_validated<T, F>(
        &self,
        role: &str,
        system: &str,
        input: &Value,
        mut validate: F,
    ) -> Result<T>
    where
        T: DeserializeOwned,
        F: FnMut(&T) -> Result<()>,
    {
        let logical_id = logical_request_id();
        let mut last_failure: Option<RecoveryFailure> = None;
        for attempt in 1..=JSON_MAX_ATTEMPTS {
            let request_system = match &last_failure {
                Some(failure) => recovery_system(system, attempt, failure),
                None => system.to_owned(),
            };
            let (text, call_path, transport_attempt) = self
                .request_transport(role, &request_system, input, Some(attempt), &logical_id)
                .await
                .with_context(|| match &last_failure {
                    Some(failure) => format!(
                        "JSON recovery attempt {attempt} transport/admission failed after {} ({:#})",
                        failure.diagnostic, failure.error
                    ),
                    None => "initial JSON request transport/admission failed".into(),
                })?;
            let value = match decode_model_json_detailed(&text) {
                Ok(value) => value,
                Err(failure) => {
                    self.record_format_outcome(
                        &call_path,
                        &logical_id,
                        attempt,
                        transport_attempt,
                        "parse_error",
                        Some(&failure.diagnostic),
                    )
                    .await?;
                    last_failure = Some(RecoveryFailure::parse(failure));
                    continue;
                }
            };
            match validate(&value) {
                Ok(()) => {
                    self.record_format_outcome(
                        &call_path,
                        &logical_id,
                        attempt,
                        transport_attempt,
                        "valid",
                        None,
                    )
                    .await?;
                    return Ok(value);
                }
                Err(error) => {
                    let failure = RecoveryFailure::validation(error);
                    self.record_format_outcome(
                        &call_path,
                        &logical_id,
                        attempt,
                        transport_attempt,
                        "validation_error",
                        failure.validation_code,
                    )
                    .await?;
                    last_failure = Some(failure);
                }
            }
        }
        Err(last_failure
            .expect("the bounded JSON recovery loop always has a final failure")
            .into_error())
    }
    pub async fn request(&self, role: &str, system: &str, input: &Value) -> Result<String> {
        self.request_transport(role, system, input, None, &logical_request_id())
            .await
            .map(|(content, _, _)| content)
    }
    async fn request_transport(
        &self,
        role: &str,
        system: &str,
        input: &Value,
        format_attempt: Option<u8>,
        logical_id: &str,
    ) -> Result<(String, PathBuf, u32)> {
        let body = serde_json::to_vec(&json!({
            "model": self.model, "messages": [{"role":"system","content":system}, {"role":"user","content":serde_json::to_string(input)?}],
            "stream":false
        }))?;
        self.request_transport_body(
            role,
            body,
            WireRoute::ChatCompletions,
            format_attempt,
            logical_id,
        )
        .await
    }
    async fn request_transport_body(
        &self,
        role: &str,
        body: Vec<u8>,
        route: WireRoute,
        format_attempt: Option<u8>,
        logical_id: &str,
    ) -> Result<(String, PathBuf, u32)> {
        let mut attempt = 0u32;
        let mut transport_failures = 0u8;
        loop {
            attempt = attempt
                .checked_add(1)
                .context("physical retry counter exhausted")?;
            let error = match self
                .request_physical(role, &body, route, (logical_id, format_attempt, attempt))
                .await
            {
                Ok((content, path, transport_attempt)) => {
                    return Ok((content, path, transport_attempt));
                }
                Err(error) => error,
            };
            transport_failures += 1;
            let retryable = error
                .downcast_ref::<TransportFailure>()
                .is_some_and(TransportFailure::retryable);
            if !retryable || transport_failures == TRANSPORT_MAX_ATTEMPTS {
                return Err(error);
            }
            // Settlement and lease release complete before sleeping or re-admission.
            // A latch/error must not be hidden by transport recovery.
            self.circuit.check().await?;
            tokio::select! { biased;
                error = self.circuit.wait_open() => return Err(error),
                _ = tokio::time::sleep(self.transport_backoff[usize::from(transport_failures - 1)]) => {}
            }
        }
    }
    async fn request_physical(
        &self,
        role: &str,
        body: &[u8],
        route: WireRoute,
        correlation: (&str, Option<u8>, u32),
    ) -> Result<(String, PathBuf, u32)> {
        self.external.check()?;
        let (logical_id, format_attempt, transport_attempt) = correlation;
        let id = self.next.fetch_add(1, Ordering::SeqCst);
        let path = self
            .directory
            .join(format!("{:08}-{}-{id}.json", std::process::id(), now_ms()));
        let mut call = Call {
            id,
            role: role.into(),
            api_route: match route {
                WireRoute::ChatCompletions => "chat_completions",
                WireRoute::Responses => "responses",
            },
            model_requested: self.model.clone(),
            model_reported: None,
            started_ms: now_ms(),
            ended_ms: None,
            status: "in_flight".into(),
            http_status: None,
            admission_wait_seconds: 0.0,
            availability_wait_seconds: 0.0,
            logical_request_id: logical_id.to_owned(),
            request_bytes: body.len(),
            api_seconds: None,
            input_tokens: None,
            output_tokens: None,
            cost: None,
            diagnostic: None,
            transport_cause: None,
            format_attempt,
            transport_attempt,
            format_status: format_attempt.map(|_| "awaiting_response".into()),
            parse_diagnostic: None,
            response_bytes: None,
            semantic_recovery_request: (role == "semantic_correction")
                .then(|| serde_json::from_slice(body).context("semantic recovery request JSON"))
                .transpose()?,
            semantic_recovery_response: None,
        };
        // Publish the external in-flight receipt before physical admission.
        // Waiting/cancellation therefore leaves an auditable unknown attempt.
        let _pending_receipt = self.external.create(&call)?;
        let mut availability_wait = Duration::ZERO;
        let mut admission_wait = Duration::ZERO;
        let lease = loop {
            self.external.check()?;
            self.circuit.check().await?;
            let started = Instant::now();
            let delay = self.availability.remaining(false).await?;
            if !delay.is_zero() {
                self.availability.wait(&self.circuit, delay).await?;
                availability_wait += started.elapsed();
                continue;
            }
            let lease = tokio::select! { biased;
                error = self.external.wait_lost() => return Err(error),
                error = self.circuit.wait_open() => return Err(error),
                lease = self.gate.acquire() => lease?
            };
            admission_wait += lease.admission_wait();
            self.circuit.check().await?;
            // A 503 may have arrived while this request was queued for a slot.
            // Claim one recovery admission under the file lock; losers release
            // their physical lease before any backpressure wait.
            let delay = self.availability.remaining(true).await?;
            if delay.is_zero() {
                break lease;
            }
            drop(lease);
            let started = Instant::now();
            self.availability.wait(&self.circuit, delay).await?;
            availability_wait += started.elapsed();
        };
        call.started_ms = now_ms();
        call.admission_wait_seconds = admission_wait.as_secs_f64();
        call.availability_wait_seconds = availability_wait.as_secs_f64();
        let _ = atomic_json(&path, &call);
        let lease = lease;
        self.external.transition(&call)?;
        self.external.check()?;
        let started = Instant::now();
        let endpoint = match route {
            WireRoute::ChatCompletions => self.endpoint.clone(),
            WireRoute::Responses => format!(
                "{}/responses",
                self.endpoint
                    .strip_suffix("/chat/completions")
                    .context("invalid model endpoint")?
            ),
        };
        let request = self
            .http
            .post(endpoint)
            .bearer_auth(&self.secret)
            .header(reqwest::header::CONTENT_TYPE, "application/json")
            .body(body.to_vec())
            .timeout(self.timeout)
            .send();
        let response = tokio::select! { biased;
            error = self.external.wait_lost() => return Err(error),
            error = self.circuit.wait_open() => { call.status = "interrupted_unknown".into(); call.diagnostic = Some("experiment circuit opened".into()); call.ended_ms=Some(now_ms()); self.external.transition(&call)?; let _ = atomic_json(&path,&call); return Err(error); },
            response = request => response
        };
        call.api_seconds = Some(started.elapsed().as_secs_f64());
        call.ended_ms = Some(now_ms());
        let response = match response {
            Ok(response) => response,
            Err(error) => {
                call.status = "api_error".into();
                let failure = TransportFailure::from_reqwest(&error, false);
                call.diagnostic = Some(failure.to_string());
                call.transport_cause = transport_io_cause(&error);
                self.external.transition(&call)?;
                let _ = atomic_json(&path, &call);
                self.circuit
                    .settle(
                        false,
                        None,
                        call.diagnostic.as_deref().unwrap_or("transport"),
                    )
                    .await?;
                return Err(failure.into());
            }
        };
        let status = response.status();
        call.http_status = Some(status.as_u16());
        if !status.is_success() {
            call.status = "api_error".into();
            call.diagnostic = Some(format!("http_{}", status.as_u16()));
            self.external.transition(&call)?;
            let _ = atomic_json(&path, &call);
            let retry_after = response
                .headers()
                .get(reqwest::header::RETRY_AFTER)
                .and_then(|value| value.to_str().ok())
                .and_then(|value| value.trim().parse::<u64>().ok())
                .map(Duration::from_secs);
            drop(lease);
            // Poll both durable workers together: cancellation during pause
            // publication must not lose settlement of this physical failure.
            // Recovery cannot begin until both operations have completed.
            let (availability_result, settlement_result) = tokio::join!(
                async {
                    match status.as_u16() {
                        429 if self.recover_rate_limits => {
                            self.availability.publish_rate_limit(retry_after).await
                        }
                        503 => self.availability.publish().await,
                        403 => self.availability.publish_refusal().await,
                        _ => Ok(()),
                    }
                },
                self.circuit.settle(false, Some(status.as_u16()), "http")
            );
            settlement_result?;
            availability_result?;
            return Err(TransportFailure::Http(status.as_u16()).into());
        }
        // Retain the physical lease and cancellation monitor through body download.
        let body = tokio::select! { biased;
            error=self.external.wait_lost()=>return Err(error),
            error=self.circuit.wait_open()=>{call.status="interrupted_unknown".into();call.ended_ms=Some(now_ms());self.external.transition(&call)?;let _ = atomic_json(&path,&call);return Err(error);},
            body=tokio::time::timeout(self.timeout.saturating_sub(started.elapsed()), response.bytes())=>body
        };
        call.api_seconds = Some(started.elapsed().as_secs_f64());
        call.ended_ms = Some(now_ms());
        let bytes = match body {
            Ok(Ok(bytes)) => bytes,
            result => {
                if let Ok(Err(error)) = &result {
                    call.transport_cause = transport_io_cause(error);
                }
                let failure = match result {
                    Err(_) => TransportFailure::Timeout,
                    Ok(Err(error)) => TransportFailure::from_reqwest(&error, true),
                    Ok(Ok(_)) => unreachable!(),
                };
                call.status = "api_error".into();
                call.diagnostic = Some(failure.to_string());
                self.external.transition(&call)?;
                let _ = atomic_json(&path, &call);
                self.circuit
                    .settle(false, Some(status.as_u16()), "body_download")
                    .await?;
                return Err(failure.into());
            }
        };
        call.api_seconds = Some(started.elapsed().as_secs_f64());
        call.ended_ms = Some(now_ms());
        let parsed: Result<Value, _> = serde_json::from_slice(&bytes);
        let content = parsed.as_ref().ok().and_then(|value| match route {
            WireRoute::ChatCompletions => value["choices"][0]["message"]["content"]
                .as_str()
                .map(str::to_owned),
            WireRoute::Responses => value["output"]
                .as_array()
                .and_then(|_| std::str::from_utf8(&bytes).ok())
                .map(str::to_owned),
        });
        if content.is_none() {
            call.status = "api_error".into();
            call.diagnostic = Some("invalid_upstream_response_envelope".into());
            self.external.transition(&call)?;
            let _ = atomic_json(&path, &call);
            self.circuit
                .settle(false, Some(status.as_u16()), "upstream_protocol")
                .await?;
            bail!("upstream response envelope invalid (body omitted)");
        }
        if let Ok(ref value) = parsed {
            call.model_reported = value["model"].as_str().map(str::to_owned);
            call.input_tokens = value["usage"][match route {
                WireRoute::ChatCompletions => "prompt_tokens",
                WireRoute::Responses => "input_tokens",
            }]
            .as_u64();
            call.output_tokens = value["usage"][match route {
                WireRoute::ChatCompletions => "completion_tokens",
                WireRoute::Responses => "output_tokens",
            }]
            .as_u64();
        }
        call.response_bytes = content.as_ref().map(String::len);
        if call.semantic_recovery_request.is_some() {
            call.semantic_recovery_response = content.clone();
        }
        call.format_status = format_attempt.map(|_| "awaiting_validation".into());
        call.status = "api_ok".into();
        self.external.transition(&call)?;
        let _ = atomic_json(&path, &call);
        self.circuit
            .settle(true, Some(status.as_u16()), "http")
            .await?;
        drop(lease);
        Ok((
            content.context("model content missing")?,
            path,
            transport_attempt,
        ))
    }
    async fn record_format_outcome(
        &self,
        path: &Path,
        logical_id: &str,
        format_attempt: u8,
        transport_attempt: u32,
        status: &str,
        diagnostic: Option<&str>,
    ) -> Result<()> {
        let mut row: Value = serde_json::from_slice(&tokio::fs::read(path).await?)?;
        row["format_attempt"] = json!(format_attempt);
        row["format_status"] = json!(status);
        row["parse_diagnostic"] = json!(diagnostic);
        self.external.format_outcome(
            logical_id,
            Some(format_attempt),
            transport_attempt,
            status,
            diagnostic,
        )?;
        atomic_json(path, &row)
    }
    pub async fn mark_interrupted(&self) -> Result<()> {
        self.external.mark_interrupted()?;
        let Ok(mut entries) = tokio::fs::read_dir(&self.directory).await else {
            return Ok(());
        };
        while let Some(entry) = entries.next_entry().await? {
            if entry.path().extension().and_then(|s| s.to_str()) != Some("json") {
                continue;
            }
            let mut row: Value = serde_json::from_slice(&tokio::fs::read(entry.path()).await?)?;
            if row["status"] == "in_flight" {
                row["status"] = "interrupted_unknown".into();
                row["ended_ms"] = json!(now_ms());
                let _ = atomic_json(&entry.path(), &row);
            }
        }
        self.external.mark_interrupted()?;
        Ok(())
    }
}
impl HttpClientExt for RigResponsesTransport {
    fn send(
        &self,
        req: Request<Bytes>,
    ) -> impl Future<Output = rig_http_client::Result<RigHttpResponse<LazyBody>>> + Send + 'static
    {
        let this = self.clone();
        async move {
            let expected = format!(
                "{}/responses",
                this.client
                    .endpoint
                    .strip_suffix("/chat/completions")
                    .ok_or_else(|| rig_http_client::Error::permanent(anyhow::anyhow!(
                        "invalid model endpoint"
                    )))?
            );
            if req.method() != rig_http_client::Method::POST || req.uri().to_string() != expected {
                return Err(rig_http_client::Error::permanent(anyhow::anyhow!(
                    "Rig transport accepts only the configured Responses endpoint"
                )));
            }
            let (body, _, _) = this
                .client
                .request_transport_body(
                    &this.role,
                    req.body().to_vec(),
                    WireRoute::Responses,
                    None,
                    &logical_request_id(),
                )
                .await
                .map_err(|error| {
                    if retryable_task_error(&error) {
                        // Rig erases the nested anyhow error type. Keep an
                        // explicit marker for the controller's task retry.
                        rig_http_client::Error::transient(TaskRetryableTransport)
                    } else {
                        rig_http_client::Error::permanent(error)
                    }
                })?;
            let body: LazyBody = Box::pin(async move { Ok(Bytes::from(body)) });
            RigHttpResponse::builder()
                .status(200)
                .header("content-type", "application/json")
                .body(body)
                .map_err(rig_http_client::Error::Protocol)
        }
    }

    fn send_multipart(
        &self,
        _req: Request<MultipartForm>,
    ) -> impl Future<Output = rig_http_client::Result<RigHttpResponse<LazyBody>>> + Send + 'static
    {
        async {
            Err(rig_http_client::Error::permanent(anyhow::anyhow!(
                "multipart requests are unsupported for SpecBridge"
            )))
        }
    }

    fn send_streaming(
        &self,
        _req: Request<Bytes>,
    ) -> impl Future<Output = rig_http_client::Result<StreamingResponse>> + Send {
        async {
            Err(rig_http_client::Error::permanent(anyhow::anyhow!(
                "streaming requests are unsupported for SpecBridge"
            )))
        }
    }
}

fn logical_request_id() -> String {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    format!(
        "{}-{}-{}",
        std::process::id(),
        now_ms(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )
}

const JSON_MAX_ATTEMPTS: u8 = 4;
// Three retries after the initial physical request.
const TRANSPORT_MAX_ATTEMPTS: u8 = 4;

#[derive(Debug)]
struct TaskRetryableTransport;
impl std::fmt::Display for TaskRetryableTransport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("bounded transient model transport exhausted")
    }
}
impl std::error::Error for TaskRetryableTransport {}

/// A task may be replayed only after bounded physical transport recovery has
/// exhausted a transient failure. Rig and anyhow both preserve error sources.
/// Circuit/admission/storage/protocol failures never qualify.
pub(crate) fn retryable_task_error(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        cause
            .downcast_ref::<TransportFailure>()
            .is_some_and(TransportFailure::retryable)
            || cause.is::<TaskRetryableTransport>()
            || cause
                .downcast_ref::<PromptError>()
                .is_some_and(|prompt| match prompt {
                    PromptError::Report(report) => {
                        report.kind == ErrorKind::Http && report.retryable
                    }
                    PromptError::Provider(provider) => {
                        provider.kind() == ErrorKind::Http && provider.is_retryable()
                    }
                    _ => false,
                })
    })
}

/// Only physical network failures enter transport recovery. All other error
/// sources (including circuit/admission/storage/protocol) remain ordinary errors.
#[derive(Debug)]
enum TransportFailure {
    Timeout,
    Connection,
    Http(u16),
    BodyDownload,
    Request,
}
impl TransportFailure {
    fn from_reqwest(error: &reqwest::Error, body: bool) -> Self {
        if error.is_timeout() {
            Self::Timeout
        } else if error.is_connect() || connection_io_error(error) {
            Self::Connection
        } else if body {
            Self::BodyDownload
        } else {
            Self::Request
        }
    }
    fn retryable(&self) -> bool {
        matches!(
            self,
            Self::Timeout | Self::Connection | Self::Http(408 | 429 | 500 | 502 | 503 | 504)
        )
    }
}
impl std::fmt::Display for TransportFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Timeout => f.write_str("api_timeout"),
            Self::Connection => f.write_str("connection_error"),
            Self::Http(status) => write!(f, "model HTTP {status} (body/credentials omitted)"),
            Self::BodyDownload => f.write_str("body_download_error"),
            Self::Request => f.write_str("request_error"),
        }
    }
}
impl std::error::Error for TransportFailure {}

fn connection_io_error(error: &(dyn std::error::Error + 'static)) -> bool {
    let mut source = Some(error);
    while let Some(error) = source {
        if let Some(io) = error.downcast_ref::<std::io::Error>() {
            if matches!(
                io.kind(),
                std::io::ErrorKind::ConnectionRefused
                    | std::io::ErrorKind::ConnectionReset
                    | std::io::ErrorKind::ConnectionAborted
                    | std::io::ErrorKind::NotConnected
                    | std::io::ErrorKind::BrokenPipe
            ) {
                return true;
            }
        }
        source = error.source();
    }
    false
}

/// Keep only stable, non-sensitive error categories in physical receipts.
fn transport_io_cause(error: &(dyn std::error::Error + 'static)) -> Option<&'static str> {
    let mut source = Some(error);
    while let Some(error) = source {
        if let Some(io) = error.downcast_ref::<std::io::Error>() {
            use std::io::ErrorKind;
            return Some(match io.kind() {
                ErrorKind::ConnectionRefused => "connection_refused",
                ErrorKind::ConnectionReset => "connection_reset",
                ErrorKind::ConnectionAborted => "connection_aborted",
                ErrorKind::NotConnected => "not_connected",
                ErrorKind::BrokenPipe => "broken_pipe",
                ErrorKind::TimedOut => "timed_out",
                ErrorKind::PermissionDenied => "permission_denied",
                ErrorKind::AddrNotAvailable => "address_not_available",
                ErrorKind::NotFound => "not_found",
                _ => "other_io_error",
            });
        }
        source = error.source();
    }
    None
}

#[derive(Debug)]
struct ParseFailure {
    diagnostic: String,
}
impl std::fmt::Display for ParseFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.diagnostic)
    }
}
impl std::error::Error for ParseFailure {}

/// Trusted, static validation guidance that may be sent to the model on recovery.
/// Supply only approved instructions and codes, never response text or secrets.
/// Other validator errors retain their cause but are not echoed into requests.
#[derive(Debug, Clone, Copy)]
pub struct ValidationFeedback {
    code: &'static str,
    feedback: &'static str,
}
impl ValidationFeedback {
    pub const fn new(code: &'static str, feedback: &'static str) -> Self {
        Self { code, feedback }
    }
    pub const fn recovery_message(&self) -> (&'static str, &'static str) {
        (self.code, self.feedback)
    }
}
impl std::fmt::Display for ValidationFeedback {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("model output validation failed")
    }
}
impl std::error::Error for ValidationFeedback {}

struct RecoveryFailure {
    diagnostic: String,
    validation_code: Option<&'static str>,
    error: anyhow::Error,
}
impl RecoveryFailure {
    fn parse(failure: ParseFailure) -> Self {
        Self {
            diagnostic: failure.diagnostic.clone(),
            validation_code: None,
            error: failure.into(),
        }
    }
    fn validation(error: anyhow::Error) -> Self {
        let (code, diagnostic) = match error.downcast_ref::<ValidationFeedback>() {
            Some(feedback) => (
                feedback.code,
                format!("{}: {}", feedback.code, feedback.feedback),
            ),
            None => (
                "caller_validation_failed",
                "caller_validation_failed: satisfy the original schema and skill constraints"
                    .into(),
            ),
        };
        Self {
            diagnostic,
            validation_code: Some(code),
            error,
        }
    }
    fn into_error(self) -> anyhow::Error {
        self.error.context(format!(
            "model JSON recovery exhausted after {JSON_MAX_ATTEMPTS} format attempts: {}",
            self.diagnostic
        ))
    }
}
fn recovery_system(system: &str, attempt: u8, failure: &RecoveryFailure) -> String {
    // Never echo the rejected response or arbitrary validator error text into a request.
    format!(
        "{system}\n\nJSON recovery attempt {attempt}/{JSON_MAX_ATTEMPTS}. Previous output rejected: {}. Return exactly one ```json newline code block containing one complete valid JSON value conforming to the original schema. No other code fences outside JSON strings. Correct the error; preserve the original task and constraints.",
        failure.diagnostic
    )
}
fn parse_failure(diagnostic: &str) -> ParseFailure {
    ParseFailure {
        diagnostic: diagnostic.into(),
    }
}

fn decode_model_json_detailed<T: DeserializeOwned>(text: &str) -> Result<T, ParseFailure> {
    let opening = text
        .find("```")
        .ok_or_else(|| parse_failure("missing_json_fence"))?;
    let after_opening = &text[opening + 3..];
    let body = after_opening
        .strip_prefix("json\r\n")
        .or_else(|| after_opening.strip_prefix("json\n"))
        .ok_or_else(|| parse_failure("invalid_fence_tag: only json-tagged fence accepted"))?;
    // Only quotes and escapes control fence recognition. A backtick sequence inside
    // a JSON string (including source/proof fields) is ordinary string content.
    let bytes = body.as_bytes();
    let mut quoted = false;
    let mut escaped = false;
    let mut closing = None;
    for (index, &byte) in bytes.iter().enumerate() {
        if quoted {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                quoted = false;
            }
        } else if byte == b'"' {
            quoted = true;
        } else if bytes[index..].starts_with(b"```") {
            closing = Some(index);
            break;
        }
    }
    let closing = closing.ok_or_else(|| parse_failure("missing_closing_json_fence"))?;
    if body[closing + 3..].contains("```") {
        return Err(parse_failure("multiple_fences_outside_json"));
    }
    // Parse the complete block before deserializing T: no fragment search or concatenation.
    let value: Value = serde_json::from_str(body[..closing].trim()).map_err(|error| {
        // serde errors may contain response fragments; keep only category and position.
        parse_failure(&format!(
            "json_{:?}_error at line {} column {}",
            error.classify(),
            error.line(),
            error.column()
        ))
    })?;
    serde_json::from_value(value).map_err(|_| parse_failure("schema_deserialization_failed"))
}

#[cfg(test)]
fn decode_model_json<T: DeserializeOwned>(text: &str) -> Result<T> {
    decode_model_json_detailed(text).map_err(Into::into)
}

#[cfg(test)]
#[path = "llm_tests.rs"]
mod tests;
