use super::*;
#[path = "llm_recovery_tests.rs"]
mod recovery;
use std::sync::atomic::AtomicUsize;
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::TcpListener,
};
fn root(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "nlspec-rust-http-{label}-{}-{}",
        std::process::id(),
        now_ms()
    ))
}
async fn client(endpoint: String, dir: &Path, circuit: Circuit) -> Result<LlmClient> {
    client_with_limit(endpoint, dir, circuit, Some(8)).await
}
async fn client_with_limit(
    endpoint: String,
    dir: &Path,
    circuit: Circuit,
    limit: Option<usize>,
) -> Result<LlmClient> {
    let directory = dir.join("calls");
    tokio::fs::create_dir_all(&directory).await?;
    Ok(LlmClient {
        http: reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .retry(reqwest::retry::never())
            .build()?,
        endpoint,
        secret: "offline-fixture".into(),
        model: "gpt-6-luna".into(),
        gate: MachineGate::llm(limit).await?,
        recover_rate_limits: false,
        availability: {
            let mut availability = Availability::new(&circuit);
            // Scoped fixture timings; production has no delay override/bypass.
            availability.rate_limit_pause = Duration::from_millis(150);
            availability.pause = Duration::from_millis(150);
            availability.recovery = Duration::from_millis(300);
            availability.spacing = Duration::from_millis(60);
            availability
        },
        circuit,
        external: ExternalReceipts::open(dir, &directory)?,
        directory,
        next: Arc::new(AtomicU64::new(0)),
        timeout: Duration::from_secs(5),
        transport_backoff: [
            Duration::from_millis(2),
            Duration::from_millis(4),
            Duration::from_millis(8),
        ],
    })
}
#[tokio::test]
async fn rig_responses_tool_loop_uses_accounted_physical_requests() -> Result<()> {
    use rig_agent::prelude::*;
    use rig_core::{completion::Effort, tool::builtin::ThinkTool};
    let dir = root("rig-responses-tool-loop");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let worker = tokio::spawn(async move {
        let mut requests = Vec::new();
        for turn in 0..2 {
            let (mut socket, _) = listener.accept().await.unwrap();
            let mut buffer = vec![0u8; 65536];
            let bytes = socket.read(&mut buffer).await.unwrap();
            let request = String::from_utf8_lossy(&buffer[..bytes]).to_string();
            requests.push(request);
            let output = if turn == 0 {
                json!([{"type":"function_call","id":"fc_1","call_id":"call_1","name":"think","arguments":"{\"thought\":\"check schema\"}","status":"completed"}])
            } else {
                json!([{"type":"message","id":"msg_1","role":"assistant","status":"completed","content":[{"type":"output_text","text":"{\"ok\":true}","annotations":[]}] }])
            };
            let body = json!({"id":format!("resp_{turn}"),"object":"response","created_at":0,"status":"completed","model":"gpt-6-luna","output":output,"usage":{"input_tokens":10,"output_tokens":5,"total_tokens":15}}).to_string();
            let response = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nContent-Type: application/json\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            socket.write_all(response.as_bytes()).await.unwrap();
        }
        requests
    });
    let client = client(
        format!("http://{address}/v1/chat/completions"),
        &dir,
        circuit.clone(),
    )
    .await?;
    let model = client
        .rig_responses_client("candidate")
        .completion(client.model_id());
    let agent = AgentBuilder::new(model)
        .preamble("Return JSON after thinking")
        .reasoning(Effort::High)
        .tool(ThinkTool)
        .default_max_turns(4)
        .build();
    let answer = agent.prompt("test").await?.output();
    assert_eq!(answer, "{\"ok\":true}");
    let requests = worker.await?;
    assert_eq!(requests.len(), 2);
    assert!(
        requests
            .iter()
            .all(|request| request.starts_with("POST /v1/responses "))
    );
    assert!(requests[0].contains("\"tools\""));
    assert!(requests[1].contains("function_call_output"));
    let state = circuit.state().await?;
    assert_eq!(state.settled, 2);
    assert_eq!(state.failure_rate(), 0.0);
    let calls = std::fs::read_dir(dir.join("calls"))?.collect::<std::io::Result<Vec<_>>>()?;
    assert_eq!(calls.len(), 2);
    for call in calls {
        let receipt: Value = serde_json::from_slice(&std::fs::read(call.path())?)?;
        assert_eq!(receipt["api_route"], "responses");
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
async fn server(
    code: u16,
    body: &str,
) -> Result<(String, Arc<AtomicUsize>, tokio::task::JoinHandle<()>)> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let body = body.to_owned();
    let count = Arc::new(AtomicUsize::new(0));
    let calls = count.clone();
    let worker = tokio::spawn(async move {
        while let Ok((mut socket, _)) = listener.accept().await {
            let mut buffer = [0u8; 16384];
            let _ = socket.read(&mut buffer).await;
            calls.fetch_add(1, Ordering::SeqCst);
            let response = format!(
                "HTTP/1.1 {code} fixture\r\nContent-Length: {}\r\nContent-Type: application/json\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = socket.write_all(response.as_bytes()).await;
        }
    });
    Ok((
        format!("http://{address}/v1/chat/completions"),
        count,
        worker,
    ))
}
#[tokio::test]
async fn rig_504_exhaustion_preserves_task_retry_marker() -> Result<()> {
    use rig_agent::prelude::*;
    let dir = root("rig-504-task-retry");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(504, "offline fixture").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let model = client
        .rig_responses_client("candidate")
        .completion(client.model_id());
    let agent = AgentBuilder::new(model).preamble("fixture").build();
    let error = agent.prompt("fixture").await.unwrap_err();
    assert!(retryable_task_error(&anyhow::Error::new(error)));
    assert_eq!(count.load(Ordering::SeqCst), 4);
    assert_eq!(circuit.state().await?.settled, 4);
    assert!(!circuit.state().await?.latched);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
#[tokio::test]
async fn rig_task_retry_does_not_override_open_circuit() -> Result<()> {
    use rig_agent::prelude::*;
    let dir = root("rig-504-circuit-stop");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    for _ in 0..9 {
        circuit.settle(true, Some(200), "http").await?;
    }
    let (url, count, worker) = server(504, "offline fixture").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let model = client
        .rig_responses_client("candidate")
        .completion(client.model_id());
    let agent = AgentBuilder::new(model).preamble("fixture").build();
    let error = agent.prompt("fixture").await.unwrap_err();
    assert!(!retryable_task_error(&anyhow::Error::new(error)));
    assert_eq!(count.load(Ordering::SeqCst), 2);
    assert!(circuit.state().await?.latched);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
#[tokio::test]
async fn http_504_trips_after_ten_and_blocks_further_physical_requests() -> Result<()> {
    let dir = root("504");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(504, "{\"error\":\"offline fixture\"}").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    // Four bounded attempts per call; the tenth physical failure latches the
    // circuit during the third logical call. Later calls perform no HTTP request.
    for _ in 0..4 {
        assert!(
            client
                .request("method", "fixture", &json!({}))
                .await
                .is_err()
        );
    }
    assert!(circuit.state().await?.latched);
    assert!(
        client
            .request("judge", "fixture", &json!({}))
            .await
            .is_err()
    );
    assert_eq!(count.load(Ordering::SeqCst), 10);
    assert_eq!(circuit.state().await?.settled, 10);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
#[tokio::test]
async fn api_success_is_not_reclassified_as_schema_failure() -> Result<()> {
    let dir = root("schema");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url,count,worker)=server(200,"{\"model\":\"gpt-6-luna\",\"choices\":[{\"message\":{\"content\":\"not json\"}}],\"usage\":{\"prompt_tokens\":1,\"completion_tokens\":1}}").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    assert!(
        client
            .json::<Value>("analysis", "fixture", &json!({}))
            .await
            .is_err()
    );
    let state = circuit.state().await?;
    assert_eq!(state.settled, 4);
    assert_eq!(count.load(Ordering::SeqCst), 4);
    assert_eq!(state.failure_rate(), 0.0);
    assert!(!dir.join("api-availability.json").exists());
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
#[tokio::test]
async fn nested_roles_share_eight_physical_leases() -> Result<()> {
    let dir = root("leases");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(
        200,
        "{\"model\":\"gpt-6-luna\",\"choices\":[{\"message\":{\"content\":\"{}\"}}]}",
    )
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let mut tasks = vec![];
    for _ in 0..24 {
        let c = client.clone();
        tasks.push(tokio::spawn(async move {
            c.request("proof", "fixture", &json!({})).await
        }));
    }
    for task in tasks {
        task.await??;
    }
    assert_eq!(count.load(Ordering::SeqCst), 24);
    assert_eq!(circuit.state().await?.settled, 24);
    assert!((1..=32).contains(&client.gate.machine_width()));
    assert_eq!(
        client.gate.local_width(),
        client.gate.machine_width().min(8)
    );
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn strict_json_contract_accepts_prose_but_never_scans_or_selects_fragments() {
    let value: Value = decode_model_json("notes\n```json\n{\"ok\":true}\n```\ndone").unwrap();
    assert_eq!(value["ok"], true);
    for text in [
        "{}",
        "```lean\n{}\n```",
        "```json\n{}\n```\n```json\n{}\n```",
        "```json\n{} {}\n```",
    ] {
        assert!(decode_model_json::<Value>(text).is_err());
    }
}

#[test]
fn independent_clients_share_thirty_two_kernel_slots_and_preserve_lower_limits() -> Result<()> {
    const CHILD: &str = "NLSPEC_HTTP_GATE_OFFLINE_TEST_CHILD";
    if let Ok(scenario) = std::env::var(CHILD) {
        let (machine, caller, expected) = match scenario.as_str() {
            "lower-callers" => (32, Some(4), 8),
            "lower-environment" => (8, None, 8),
            _ => (32, None, 32),
        };
        return tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?
            .block_on(check_shared_physical_limit(machine, caller, expected));
    }
    for (scenario, ceiling) in [
        ("default", None),
        ("legacy-high", Some("128")),
        ("lower-callers", Some("128")),
        ("lower-environment", Some("8")),
    ] {
        let directory = root(scenario);
        std::fs::create_dir_all(&directory)?;
        let mut command = std::process::Command::new(std::env::current_exe()?);
        command
            .arg("llm::tests::independent_clients_share_thirty_two_kernel_slots_and_preserve_lower_limits")
            .arg("--exact")
            .env(CHILD, scenario)
            .env("NLSPEC_LLM_LOCK_DIR", directory.join("slots"))
            .env_remove("NLSPEC_LLM_MAX_CONCURRENCY");
        if let Some(ceiling) = ceiling {
            command.env("NLSPEC_LLM_MAX_CONCURRENCY", ceiling);
        }
        let status = command.status()?;
        std::fs::remove_dir_all(directory)?;
        ensure!(
            status.success(),
            "shared physical gate scenario {scenario} failed"
        );
    }
    Ok(())
}

async fn check_shared_physical_limit(
    machine: usize,
    caller: Option<usize>,
    expected: usize,
) -> Result<()> {
    let dir = root("physical-peak");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let active = Arc::new(AtomicUsize::new(0));
    let peak = Arc::new(AtomicUsize::new(0));
    let observed = peak.clone();
    let current = active.clone();
    let responses = Arc::new(tokio::sync::Semaphore::new(0));
    let release = responses.clone();
    let (arrived, mut arrivals) = tokio::sync::mpsc::unbounded_channel();
    let worker = tokio::spawn(async move {
        while let Ok((mut socket, _)) = listener.accept().await {
            let active = current.clone();
            let peak = observed.clone();
            let release = release.clone();
            let arrived = arrived.clone();
            tokio::spawn(async move {
                let mut buffer = [0u8; 8192];
                let _ = socket.read(&mut buffer).await;
                let n = active.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(n, Ordering::SeqCst);
                arrived.send(()).unwrap();
                release.acquire().await.unwrap().forget();
                active.fetch_sub(1, Ordering::SeqCst);
                let body =
                    "{\"model\":\"gpt-6-luna\",\"choices\":[{\"message\":{\"content\":\"{}\"}}]}";
                let response = format!(
                    "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = socket.write_all(response.as_bytes()).await;
            });
        }
    });
    let url = format!("http://{address}/v1/chat/completions");
    let a = client_with_limit(url.clone(), &dir.join("a"), circuit.clone(), caller).await?;
    let b = client_with_limit(url, &dir.join("b"), circuit.clone(), caller).await?;
    for client in [&a, &b] {
        assert_eq!(client.gate.machine_width(), machine);
        assert_eq!(client.gate.local_width(), caller.unwrap_or(machine));
    }
    let mut tasks = vec![];
    for i in 0..64 {
        let c = if i % 2 == 0 { a.clone() } else { b.clone() };
        tasks.push(tokio::spawn(async move {
            c.request("judge", "offline fixture", &json!({})).await
        }));
    }
    // Hold responses until the full expected width is physically in flight.
    tokio::time::timeout(Duration::from_secs(3), async {
        for _ in 0..expected {
            assert_eq!(arrivals.recv().await, Some(()));
        }
    })
    .await?;
    assert!(
        tokio::time::timeout(Duration::from_millis(100), arrivals.recv())
            .await
            .is_err(),
        "physical requests exceeded the shared or caller limit"
    );
    assert_eq!(active.load(Ordering::SeqCst), expected);
    if let Some(limit) = caller {
        assert_eq!(a.gate.snapshot().active, limit as u64);
        assert_eq!(b.gate.snapshot().active, limit as u64);
    }
    responses.add_permits(64);
    for task in tasks {
        task.await??;
    }
    assert_eq!(peak.load(Ordering::SeqCst), expected);
    assert_eq!(active.load(Ordering::SeqCst), 0);
    assert_eq!(circuit.state().await?.settled, 64);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
