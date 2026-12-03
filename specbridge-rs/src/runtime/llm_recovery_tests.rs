use super::*;

#[tokio::test]
async fn forbidden_refusal_pauses_later_role_without_retrying_same_logical_request() -> Result<()> {
    let dir = root("availability-403");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (bad_url, bad_count, bad_worker) = server(403, "private refusal detail").await?;
    let refusing = client(bad_url, &dir.join("refusing"), circuit.clone()).await?;
    let (url, later_count, worker) =
        server(200, r#"{"choices":[{"message":{"content":"{}"}}]}"#).await?;
    let later = client(url, &dir.join("later"), circuit.clone()).await?;
    // Client creation is not an availability wait; finish it before refusal.
    let error = refusing
        .request("training_alignment", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(matches!(
        error.downcast_ref::<TransportFailure>(),
        Some(TransportFailure::Http(403))
    ));
    assert_eq!(bad_count.load(Ordering::SeqCst), 1);
    assert_eq!(circuit.state().await?.settled, 1);
    assert!(!circuit.state().await?.latched);
    assert!(dir.join("api-availability.json").exists());

    later.request("encode", "fixture", &json!({})).await?;
    let row = call_rows(&later).await?.remove(0);
    assert!(row["availability_wait_seconds"].as_f64().unwrap() >= 0.10);
    assert_eq!(row["transport_attempt"], 1);
    assert_eq!(later_count.load(Ordering::SeqCst), 1);
    assert_eq!(bad_count.load(Ordering::SeqCst), 1);
    assert_eq!(circuit.state().await?.settled, 2);
    bad_worker.abort();
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn three_forbidden_responses_still_latch_original_recent_twenty_policy() -> Result<()> {
    let dir = root("403-threshold");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(403, "private refusal detail").await?;
    let mut c = client(url, &dir, circuit.clone()).await?;
    c.availability.recovery = Duration::from_secs(30);
    for _ in 0..20 {
        circuit.settle(true, Some(200), "http").await?;
    }
    let input = json!({});
    let (first, second, third) = tokio::join!(
        c.request("method", "fixture", &input),
        c.request("method", "fixture", &input),
        c.request("method", "fixture", &input),
    );
    for error in [first.unwrap_err(), second.unwrap_err(), third.unwrap_err()] {
        assert!(matches!(
            error.downcast_ref::<TransportFailure>(),
            Some(TransportFailure::Http(403))
        ));
    }
    let state = circuit.state().await?;
    assert_eq!(state.policy, crate::runtime::circuit::Policy::default());
    assert_eq!(state.settled, 23);
    assert_eq!(state.recent.iter().filter(|o| !o.ok).count(), 3);
    assert_eq!(state.failure_rate(), 0.15);
    assert!(state.latched);
    assert_eq!(count.load(Ordering::SeqCst), 3);
    assert_eq!(call_rows(&c).await?.len(), 3);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn availability_503_pauses_another_client_role_and_accounts_wait() -> Result<()> {
    let dir = root("availability-shared");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (bad_url, bad_count, bad_worker) = server(503, "private upstream error").await?;
    let a = client(bad_url, &dir.join("a"), circuit.clone()).await?;
    let (url, count, worker) = server(200, r#"{"choices":[{"message":{"content":"{}"}}]}"#).await?;
    let b = client(
        url.clone(),
        &dir.join("b"),
        Circuit::open(&dir, Default::default()).await?,
    )
    .await?;
    let c = client(url, &dir.join("c"), circuit.clone()).await?;
    // Construct both independent clients before publishing the short test-only
    // pause, so their filesystem/client setup cannot consume the recovery window.
    let error = a
        .request_physical(
            "training_alignment",
            br#"{"model":"gpt-6-luna","messages":[]}"#,
            WireRoute::ChatCompletions,
            ("logical-a", None, 1),
        )
        .await
        .unwrap_err();
    assert!(matches!(
        error.downcast_ref::<TransportFailure>(),
        Some(TransportFailure::Http(503))
    ));
    assert_eq!(a.gate.snapshot().active, 0);
    let b_task = b.clone();
    let c_task = c.clone();
    let input = json!({});
    let (b_result, c_result) = tokio::join!(
        b_task.request("encode", "fixture", &input),
        c_task.request("judge", "fixture", &input)
    );
    b_result?;
    c_result?;
    let b_row = call_rows(&b).await?.remove(0);
    let c_row = call_rows(&c).await?.remove(0);
    for row in [&b_row, &c_row] {
        assert!(row["availability_wait_seconds"].as_f64().unwrap() >= 0.10);
        assert!(row["request_bytes"].as_u64().unwrap() > 0);
        assert!(row["logical_request_id"].as_str().is_some());
        // Backpressure elapsed before the physical/API start timestamp.
        assert!(
            row["api_seconds"].as_f64().unwrap()
                < row["availability_wait_seconds"].as_f64().unwrap()
        );
        assert!(
            row["admission_wait_seconds"].as_f64().unwrap()
                < row["availability_wait_seconds"].as_f64().unwrap()
        );
    }
    let starts = [
        b_row["started_ms"].as_u64().unwrap(),
        c_row["started_ms"].as_u64().unwrap(),
    ];
    assert!(
        starts[0].abs_diff(starts[1]) >= 50,
        "recovery must not release a correlated burst"
    );
    assert_ne!(b_row["logical_request_id"], c_row["logical_request_id"]);
    assert_eq!(count.load(Ordering::SeqCst), 2);
    assert_eq!(bad_count.load(Ordering::SeqCst), 1);
    assert_eq!(circuit.state().await?.settled, 3);
    bad_worker.abort();
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn availability_wait_is_cancellable_and_circuit_interruptible_without_lease() -> Result<()> {
    for trip in [false, true] {
        let dir = root(if trip {
            "availability-trip"
        } else {
            "availability-cancel"
        });
        let circuit = Circuit::open(&dir, Default::default()).await?;
        let (url, count, worker) = server(200, "{}").await?;
        let mut c = client(url, &dir, circuit.clone()).await?;
        c.availability.pause = Duration::from_secs(30);
        c.availability.publish().await?;
        let other = c.clone();
        let task =
            tokio::spawn(async move { other.request("encode", "fixture", &json!({})).await });
        // Wait until the task is actually polling the shared pause. No physical
        // request/admission should exist throughout this bounded observation.
        tokio::time::sleep(Duration::from_millis(60)).await;
        assert!(!task.is_finished());
        assert_eq!(c.gate.snapshot().admitted, 0);
        assert_eq!(c.gate.snapshot().active, 0);
        if trip {
            for _ in 0..10 {
                circuit.settle(false, Some(503), "http").await?;
            }
            let error = tokio::time::timeout(Duration::from_secs(2), task)
                .await??
                .unwrap_err();
            assert!(error.to_string().contains("api_circuit_open"));
        } else {
            task.abort();
            assert!(task.await.unwrap_err().is_cancelled());
        }
        assert_eq!(count.load(Ordering::SeqCst), 0);
        assert!(call_rows(&c).await?.is_empty());
        worker.abort();
        std::fs::remove_dir_all(dir)?;
    }
    Ok(())
}

#[tokio::test]
async fn availability_three_physical_503_trips_before_fourth_attempt() -> Result<()> {
    let dir = root("availability-threshold");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(503, "private upstream error").await?;
    let c = client(url, &dir, circuit.clone()).await?;
    for _ in 0..20 {
        circuit.settle(true, Some(200), "http").await?;
    }
    let error = c
        .request("training_alignment", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(format!("{error:#}").contains("api_circuit_open"));
    let state = circuit.state().await?;
    assert_eq!(state.policy, crate::runtime::circuit::Policy::default());
    assert_eq!(state.settled, 23);
    assert_eq!(state.recent.iter().filter(|o| !o.ok).count(), 3);
    assert_eq!(state.failure_rate(), 0.15);
    assert!(state.latched);
    assert_eq!(count.load(Ordering::SeqCst), 3);
    let rows = call_rows(&c).await?;
    assert_eq!(rows.len(), 3);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["transport_attempt"], i + 1);
        assert_eq!(row["logical_request_id"], rows[0]["logical_request_id"]);
        if i > 0 {
            assert!(row["availability_wait_seconds"].as_f64().unwrap() >= 0.10);
        }
    }
    assert!(c.request("encode", "fixture", &json!({})).await.is_err());
    assert_eq!(count.load(Ordering::SeqCst), 3);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn availability_shared_subprocess_interface() -> Result<()> {
    const CHILD: &str = "NLSPEC_OFFLINE_AVAILABILITY_CHILD";
    if let Some(dir) = std::env::var_os(CHILD) {
        return tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?
            .block_on(async {
                let circuit = Circuit::open(PathBuf::from(dir), Default::default()).await?;
                // A fresh process reads the parent's publication and uses its stored
                // spacing, independent of the new instance's production settings.
                let availability = Availability::new(&circuit);
                assert!(!availability.remaining(false).await?.is_zero());
                while !availability.remaining(true).await?.is_zero() {
                    availability
                        .wait(&circuit, Duration::from_millis(25))
                        .await?;
                }
                assert!(!availability.remaining(true).await?.is_zero());
                Ok(())
            });
    }
    let dir = root("availability-subprocess");
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?
        .block_on(async {
            let circuit = Circuit::open(&dir, Default::default()).await?;
            let mut availability = Availability::new(&circuit);
            availability.pause = Duration::from_secs(1);
            availability.recovery = Duration::from_secs(1);
            availability.spacing = Duration::from_millis(200);
            availability.publish().await
        })?;
    let status = std::process::Command::new(std::env::current_exe()?)
        .args([
            "llm::tests::recovery::availability_shared_subprocess_interface",
            "--exact",
        ])
        .env(CHILD, &dir)
        .status()?;
    ensure!(status.success(), "availability subprocess failed");
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn availability_published_while_queued_releases_slot_before_waiting() -> Result<()> {
    let dir = root("availability-admission-race");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(200, r#"{"choices":[{"message":{"content":"{}"}}]}"#).await?;
    let mut c = client_with_limit(url, &dir, circuit, Some(1)).await?;
    c.availability.pause = Duration::from_secs(30);
    let lease = c.gate.acquire().await?;
    let other = c.clone();
    let task = tokio::spawn(async move { other.request("encode", "fixture", &json!({})).await });
    tokio::time::timeout(Duration::from_secs(2), async {
        while c.gate.snapshot().waiting == 0 {
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
    })
    .await?;
    c.availability.publish().await?;
    drop(lease);
    tokio::time::timeout(Duration::from_secs(2), async {
        while c.gate.snapshot().admitted < 2 || c.gate.snapshot().active != 0 {
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
    })
    .await?;
    assert_eq!(count.load(Ordering::SeqCst), 0);
    assert!(!task.is_finished());
    task.abort();
    assert!(task.await.unwrap_err().is_cancelled());
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn transport_classification_is_an_explicit_allowlist() {
    for status in 100..=599 {
        assert_eq!(
            TransportFailure::Http(status).retryable(),
            [408, 429, 500, 502, 503, 504].contains(&status)
        );
    }
    assert!(TransportFailure::Timeout.retryable());
    assert!(TransportFailure::Connection.retryable());
    assert!(!TransportFailure::BodyDownload.retryable());
    assert!(!TransportFailure::Request.retryable());
}

#[test]
fn rig_error_chain_preserves_transient_task_retry_classification() {
    let transient = rig_http_client::Error::transient(TaskRetryableTransport);
    let transient = anyhow::Error::new(transient).context("Rig request");
    assert!(retryable_task_error(&transient));
    let permanent =
        rig_http_client::Error::permanent(anyhow::Error::new(TransportFailure::Http(400)));
    assert!(!retryable_task_error(&anyhow::Error::new(permanent)));
    assert!(!retryable_task_error(&anyhow::anyhow!("api_circuit_open")));
}

#[tokio::test]
async fn transient_504_recovers_and_transport_count_resets_per_format_attempt() -> Result<()> {
    let dir = root("transport-format");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![
        (504, "private upstream body".into()),
        (200, "bad json".into()),
        (504, "private upstream body".into()),
        (200, "```json\n{\"ok\":true}\n```".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let result: Value = client.json("method", "fixture", &json!({})).await?;
    assert_eq!(result["ok"], true);
    worker.await?;
    let requests = requests.lock().unwrap().clone();
    assert_eq!(requests.len(), 4);
    assert_eq!(requests[0], requests[1]);
    assert_eq!(requests[2], requests[3]);
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 4);
    assert!(!dir.join("api-availability.json").exists());
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["logical_request_id"], rows[0]["logical_request_id"]);
        assert_eq!(row["format_attempt"], i / 2 + 1);
        assert_eq!(row["transport_attempt"], i % 2 + 1);
        assert!(!row.to_string().contains("private upstream body"));
        assert!(!row.to_string().contains("offline-fixture"));
        if i % 2 == 0 {
            assert_eq!(row["diagnostic"], "http_504");
            assert!(row["input_tokens"].is_null());
            assert!(row["cost"].is_null());
        }
    }
    let state = circuit.state().await?;
    assert_eq!(state.settled, 4);
    assert_eq!(state.failure_rate(), 0.5);
    assert!(!state.latched);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn third_504_retry_can_succeed_on_fourth_physical_request() -> Result<()> {
    let dir = root("504-third-retry-success");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![
        (504, "private upstream body".into()),
        (504, "private upstream body".into()),
        (504, "private upstream body".into()),
        (200, "{}".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    assert_eq!(
        client.request("candidate", "fixture", &json!({})).await?,
        "{}"
    );
    worker.await?;
    assert_eq!(requests.lock().unwrap().len(), 4);
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 4);
    for (index, row) in rows.iter().enumerate() {
        assert_eq!(row["transport_attempt"], index + 1);
        assert_eq!(row["logical_request_id"], rows[0]["logical_request_id"]);
    }
    assert_eq!(circuit.state().await?.settled, 4);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn permanent_400_and_invalid_envelope_have_no_hidden_retry() -> Result<()> {
    for (label, status, body) in [
        ("permanent400", 400, "private error"),
        ("permanent403", 403, "private error"),
        ("envelope", 200, "{}"),
    ] {
        let dir = root(label);
        let circuit = Circuit::open(&dir, Default::default()).await?;
        let (url, count, worker) = server(status, body).await?;
        let client = client(url, &dir, circuit.clone()).await?;
        assert!(
            client
                .json::<Value>("method", "fixture", &json!({}))
                .await
                .is_err()
        );
        assert_eq!(count.load(Ordering::SeqCst), 1);
        assert_eq!(circuit.state().await?.settled, 1);
        if status == 403 {
            assert!(dir.join("api-availability.json").exists());
        } else {
            assert!(!dir.join("api-availability.json").exists());
        }
        let rows = call_rows(&client).await?;
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["transport_attempt"], 1);
        assert!(rows[0]["input_tokens"].is_null());
        worker.abort();
        std::fs::remove_dir_all(dir)?;
    }
    Ok(())
}

#[tokio::test]
async fn circuit_trip_on_first_failure_blocks_transport_retry() -> Result<()> {
    let dir = root("transport-trip");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    for _ in 0..9 {
        circuit.settle(false, Some(504), "http").await?;
    }
    let (url, count, worker) = server(504, "private error").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let error = client
        .request("method", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(error.to_string().contains("api_circuit_open"));
    assert_eq!(count.load(Ordering::SeqCst), 1);
    assert_eq!(circuit.state().await?.settled, 10);
    assert!(circuit.state().await?.latched);
    assert!(
        client
            .request("method", "fixture", &json!({}))
            .await
            .is_err()
    );
    assert_eq!(count.load(Ordering::SeqCst), 1);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

async fn await_rows(client: &LlmClient, count: usize, settled: u64) -> Result<()> {
    tokio::time::timeout(Duration::from_secs(5), async {
        loop {
            if call_rows(client).await?.len() == count
                && client.circuit.state().await?.settled == settled
            {
                return Ok::<_, anyhow::Error>(());
            }
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
    })
    .await??;
    Ok(())
}

#[tokio::test]
async fn cancellation_during_backoff_never_sends_the_next_request() -> Result<()> {
    let dir = root("transport-cancel");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(504, "private error").await?;
    let mut client = client(url, &dir, circuit.clone()).await?;
    client.transport_backoff = [Duration::from_secs(30); 3];
    let task_client = client.clone();
    let task =
        tokio::spawn(async move { task_client.request("method", "fixture", &json!({})).await });
    await_rows(&client, 1, 1).await?;
    task.abort();
    assert!(task.await.unwrap_err().is_cancelled());
    assert_eq!(count.load(Ordering::SeqCst), 1);
    assert_eq!(circuit.state().await?.settled, 1);
    assert_eq!(call_rows(&client).await?[0]["diagnostic"], "http_504");
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

// Keep accepted sockets open and drain requests without replying. This models
// an unavailable response without external networking or response tapes.
async fn silent_server() -> Result<(String, tokio::task::JoinHandle<()>)> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let worker = tokio::spawn(async move {
        let mut sockets = tokio::task::JoinSet::new();
        while let Ok((mut socket, _)) = listener.accept().await {
            sockets.spawn(async move {
                let mut buffer = [0; 4096];
                while matches!(socket.read(&mut buffer).await, Ok(n) if n > 0) {}
            });
        }
    });
    Ok((format!("http://{address}/chat/completions"), worker))
}

#[tokio::test]
async fn refused_connection_exhausts_three_retries_after_initial_request() -> Result<()> {
    let dir = root("transport-connect");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    drop(listener);
    let client = client(
        format!("http://{address}/chat/completions"),
        &dir,
        circuit.clone(),
    )
    .await?;
    let error = client
        .request("method", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(matches!(
        error.downcast_ref::<TransportFailure>(),
        Some(TransportFailure::Connection)
    ));
    assert_eq!(circuit.state().await?.settled, 4);
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 4);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["transport_attempt"], i + 1);
        assert_eq!(row["diagnostic"], "connection_error");
        assert_eq!(row["transport_cause"], "connection_refused");
        assert!(row["input_tokens"].is_null());
        assert!(row["http_status"].is_null());
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn transport_cause_records_only_whitelisted_io_kinds() {
    use std::io::{Error, ErrorKind};
    assert_eq!(
        transport_io_cause(&Error::from(ErrorKind::ConnectionRefused)),
        Some("connection_refused")
    );
    assert_eq!(
        transport_io_cause(&Error::from(ErrorKind::PermissionDenied)),
        Some("permission_denied")
    );
    assert_eq!(
        transport_io_cause(&Error::other("secret endpoint and credential")),
        Some("other_io_error")
    );
}

#[tokio::test]
async fn response_timeout_exhausts_three_retries_after_initial_request() -> Result<()> {
    let dir = root("transport-timeout");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, worker) = silent_server().await?;
    let mut client = client(url, &dir, circuit.clone()).await?;
    client.timeout = Duration::from_millis(30);
    let error = client
        .request("method", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(matches!(
        error.downcast_ref::<TransportFailure>(),
        Some(TransportFailure::Timeout)
    ));
    assert_eq!(circuit.state().await?.settled, 4);
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 4);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["transport_attempt"], i + 1);
        assert_eq!(row["diagnostic"], "api_timeout");
        assert!(row["input_tokens"].is_null());
        assert!(row["format_attempt"].is_null());
    }
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn cancellation_in_flight_retains_unknown_usage_without_retry_or_settlement() -> Result<()> {
    let dir = root("transport-cancel-inflight");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, worker) = silent_server().await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let task_client = client.clone();
    let task =
        tokio::spawn(async move { task_client.request("method", "fixture", &json!({})).await });
    await_rows(&client, 1, 0).await?;
    task.abort();
    assert!(task.await.unwrap_err().is_cancelled());
    client.mark_interrupted().await?;
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["status"], "interrupted_unknown");
    assert!(rows[0]["input_tokens"].is_null());
    assert!(rows[0]["output_tokens"].is_null());
    assert!(rows[0]["cost"].is_null());
    assert_eq!(circuit.state().await?.settled, 0);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn latched_circuit_interrupts_backoff_without_another_request() -> Result<()> {
    let dir = root("transport-backoff-latch");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(504, "private error").await?;
    let mut client = client(url, &dir, circuit.clone()).await?;
    client.transport_backoff = [Duration::from_secs(30); 3];
    let task_client = client.clone();
    let task =
        tokio::spawn(async move { task_client.request("method", "fixture", &json!({})).await });
    await_rows(&client, 1, 1).await?;
    for _ in 0..9 {
        circuit.settle(false, Some(504), "http").await?;
    }
    let error = tokio::time::timeout(Duration::from_secs(2), task)
        .await??
        .unwrap_err();
    assert!(error.to_string().contains("api_circuit_open"));
    assert_eq!(count.load(Ordering::SeqCst), 1);
    assert_eq!(call_rows(&client).await?.len(), 1);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn storage_failure_is_never_a_transport_retry() -> Result<()> {
    let dir = root("transport-storage");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(504, "private error").await?;
    let client = client(url, &dir, circuit.clone()).await?;
    std::fs::remove_dir(&client.directory)?;
    std::fs::write(&client.directory, b"not a directory")?;
    let error = client
        .request("method", "fixture", &json!({}))
        .await
        .unwrap_err();
    assert!(error.downcast_ref::<TransportFailure>().is_none());
    assert_eq!(count.load(Ordering::SeqCst), 0);
    assert_eq!(circuit.state().await?.settled, 0);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn json_strings_preserve_lean_fences_and_escape_parity() {
    let expected = json!({
        "source": "```lean\ndef f := \"x\"\n```",
        "proof": "by\n  -- \\\" ```lean ``` 😀",
        "slash": "\\",
        "nested": [{"s": "```"}]
    });
    let text = format!("explanation\n```json\r\n{expected}\n```\nfinished");
    assert_eq!(decode_model_json::<Value>(&text).unwrap(), expected);
    for text in [
        "before ```lean\n{}\n``` after ```json\n{}\n```",
        "```json\n{}\n``` trailing ```lean\nx\n```",
        "```json\n{}\n``` trailing ```",
        "```json\n{\"source\":\"unclosed ```lean\n}\n```",
        "```json\n{} {}\n```",
        "```json\n{bad} {\"ok\":true}\n```",
        "```json\n{}",
        "{}",
    ] {
        assert!(decode_model_json::<Value>(text).is_err());
    }
}

async fn sequence_server(
    replies: Vec<(u16, String)>,
) -> Result<(
    String,
    Arc<std::sync::Mutex<Vec<Value>>>,
    tokio::task::JoinHandle<()>,
)> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let requests = Arc::new(std::sync::Mutex::new(Vec::new()));
    let captured = requests.clone();
    let worker = tokio::spawn(async move {
        for (code, content) in replies {
            let (mut socket, _) = listener.accept().await.unwrap();
            let mut bytes = Vec::new();
            let header_end = loop {
                let mut buffer = [0; 4096];
                let n = socket.read(&mut buffer).await.unwrap();
                assert!(n > 0);
                bytes.extend_from_slice(&buffer[..n]);
                if let Some(i) = bytes.windows(4).position(|w| w == b"\r\n\r\n") {
                    break i + 4;
                }
            };
            let headers = String::from_utf8_lossy(&bytes[..header_end]);
            let length: usize = headers
                .lines()
                .find_map(|line| {
                    let (key, value) = line.split_once(':')?;
                    key.eq_ignore_ascii_case("content-length")
                        .then(|| value.trim().parse().unwrap())
                })
                .unwrap();
            while bytes.len() < header_end + length {
                let mut buffer = [0; 4096];
                let n = socket.read(&mut buffer).await.unwrap();
                assert!(n > 0);
                bytes.extend_from_slice(&buffer[..n]);
            }
            captured
                .lock()
                .unwrap()
                .push(serde_json::from_slice(&bytes[header_end..header_end + length]).unwrap());
            let body = json!({"model":"gpt-6-luna", "choices":[{"message":{"content":content}}],
                "usage":{"prompt_tokens":7,"completion_tokens":3}})
            .to_string();
            let response = format!(
                "HTTP/1.1 {code} fixture\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            socket.write_all(response.as_bytes()).await.unwrap();
        }
    });
    Ok((
        format!("http://{address}/v1/chat/completions"),
        requests,
        worker,
    ))
}

async fn call_rows(client: &LlmClient) -> Result<Vec<Value>> {
    let mut rows = Vec::new();
    let mut entries = tokio::fs::read_dir(&client.directory).await?;
    while let Some(entry) = entries.next_entry().await? {
        rows.push(serde_json::from_slice(
            &tokio::fs::read(entry.path()).await?,
        )?);
    }
    rows.sort_by_key(|r: &Value| r["id"].as_u64());
    Ok(rows)
}

#[tokio::test]
async fn malformed_then_valid_recovers_with_feedback_and_separate_accounting() -> Result<()> {
    let dir = root("recover");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![
        (200, "SECRET_RESPONSE not json".into()),
        (200, "```json\n{\"ok\":true}\n```".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let result: Value = client
        .json("analysis", "original instructions", &json!({"task":1}))
        .await?;
    assert_eq!(result["ok"], true);
    worker.await?;
    let requests = requests.lock().unwrap().clone();
    assert_eq!(requests.len(), 2);
    assert_eq!(requests[0]["model"], requests[1]["model"]);
    assert_eq!(requests[0]["messages"][1], requests[1]["messages"][1]);
    let feedback = requests[1]["messages"][0]["content"].as_str().unwrap();
    assert!(feedback.contains("missing_json_fence"));
    assert!(!feedback.contains("SECRET_RESPONSE"));
    let rows = call_rows(&client).await?;
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["format_status"], "parse_error");
    assert_eq!(rows[1]["format_status"], "valid");
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["format_attempt"], i + 1);
        assert_eq!(row["status"], "api_ok");
        assert_eq!(row["input_tokens"], 7);
        assert_eq!(row["output_tokens"], 3);
        assert!(!row.to_string().contains("SECRET_RESPONSE"));
        assert!(!row.to_string().contains("offline-fixture"));
    }
    assert_eq!(circuit.state().await?.settled, 2);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn approved_static_validation_feedback_reaches_next_request() -> Result<()> {
    const FEEDBACK: &str =
        "Use exact supplied index.id values, not friendly names or invented aliases";
    let typed = ValidationFeedback::new("unknown_skill_id", FEEDBACK);
    assert_eq!(typed.to_string(), "model output validation failed");
    let wrapped = anyhow::Error::new(typed).context("arbitrary validator secret");
    assert!(wrapped.downcast_ref::<ValidationFeedback>().is_some());
    let dir = root("approved-feedback");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![
        (200, "```json\n{}\n```".into()),
        (200, "```json\n{}\n```".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit).await?;
    let mut pending_error = Some(wrapped);
    client
        .json_validated::<Value, _>("skill", "fixture", &json!({}), |_| {
            match pending_error.take() {
                Some(error) => Err(error),
                None => Ok(()),
            }
        })
        .await?;
    worker.await?;
    let requests = requests.lock().unwrap().clone();
    assert_eq!(requests.len(), 2);
    let system = requests[1]["messages"][0]["content"].as_str().unwrap();
    assert!(system.contains(FEEDBACK));
    assert!(system.contains("unknown_skill_id"));
    assert!(
        !requests
            .iter()
            .any(|request| request.to_string().contains("arbitrary validator secret"))
    );
    let rows = call_rows(&client).await?;
    assert_eq!(rows[0]["parse_diagnostic"], "unknown_skill_id");
    assert!(
        !rows
            .iter()
            .any(|row| row.to_string().contains("arbitrary validator secret"))
    );
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn validator_recovers_and_final_failure_preserves_cause_without_persisting_it() -> Result<()>
{
    let dir = root("validate");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) =
        sequence_server(vec![(200, "```json\n{}\n```".into()); 4]).await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let mut validations = 0;
    let error = client
        .json_validated::<Value, _>("skill", "fixture", &json!({}), |_| {
            validations += 1;
            bail!("private validator cause")
        })
        .await
        .unwrap_err();
    worker.await?;
    assert_eq!(validations, 4);
    assert!(format!("{error:#}").contains("private validator cause"));
    assert!(format!("{error:#}").contains("exhausted after 4"));
    for request in requests.lock().unwrap().iter() {
        assert!(!request.to_string().contains("private validator cause"));
    }
    for row in call_rows(&client).await? {
        assert_eq!(row["format_status"], "validation_error");
        assert!(!row.to_string().contains("private validator cause"));
    }
    assert_eq!(circuit.state().await?.failure_rate(), 0.0);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn schema_deserialization_and_caller_validation_can_recover() -> Result<()> {
    #[derive(serde::Deserialize)]
    struct Answer {
        ok: bool,
    }
    let dir = root("schema-recover");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, _, worker) = sequence_server(vec![
        (200, "```json\n{\"ok\":\"wrong type\"}\n```".into()),
        (200, "```json\n{\"ok\":false}\n```".into()),
        (200, "```json\n{\"ok\":true}\n```".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let result = client
        .json_validated::<Answer, _>("skill", "fixture", &json!({}), |answer| {
            ensure!(answer.ok, "must be true");
            Ok(())
        })
        .await?;
    assert!(result.ok);
    worker.await?;
    assert_eq!(circuit.state().await?.settled, 3);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn circuit_opened_by_validator_blocks_recovery_admission() -> Result<()> {
    let dir = root("recovery-circuit");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, count, worker) = server(
        200,
        &json!({"choices":[{"message":{"content":"```json\n{}\n```"}}]}).to_string(),
    )
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let circuit_path = circuit.path();
    let error = client
        .json_validated::<Value, _>("skill", "fixture", &json!({}), |_| {
            // Simulate another process durably opening the shared circuit between attempts.
            let mut state: Value = serde_json::from_slice(&std::fs::read(&circuit_path)?)?;
            state["latched"] = json!(true);
            atomic_json(&circuit_path, &state)?;
            bail!("fixture validation failed")
        })
        .await
        .unwrap_err();
    assert!(format!("{error:#}").contains("api_circuit_open"));
    assert_eq!(count.load(Ordering::SeqCst), 1);
    assert_eq!(call_rows(&client).await?.len(), 1);
    worker.abort();
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn http_exhaustion_during_recovery_stops_without_another_format_attempt() -> Result<()> {
    let dir = root("recovery-http");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![
        (200, "bad".into()),
        (504, "body must not escape".into()),
        (504, "body must not escape".into()),
        (504, "body must not escape".into()),
        (504, "body must not escape".into()),
    ])
    .await?;
    let client = client(url, &dir, circuit.clone()).await?;
    let error = client
        .json::<Value>("analysis", "fixture", &json!({}))
        .await
        .unwrap_err();
    worker.await?;
    assert!(format!("{error:#}").contains("HTTP 504"));
    assert!(format!("{error:#}").contains("missing_json_fence"));
    assert!(!format!("{error:#}").contains("body must not escape"));
    assert_eq!(requests.lock().unwrap().len(), 5);
    assert_eq!(circuit.state().await?.settled, 5);
    let rows = call_rows(&client).await?;
    for (index, row) in rows.iter().enumerate().skip(1) {
        assert_eq!(row["format_attempt"], 2);
        assert_eq!(row["transport_attempt"], index);
        assert_eq!(row["diagnostic"], "http_504");
        assert!(row["input_tokens"].is_null());
        assert!(row["output_tokens"].is_null());
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn admission_above_thirty_two_is_rejected_before_environment_loading() -> Result<()> {
    let dir = root("invalid-admission32");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    for limit in [0, 33, 128] {
        let result = LlmClient::from_environment_with_limit(
            Path::new("/nonexistent-offline-repository"),
            &dir,
            "offline-fixture",
            circuit.clone(),
            limit,
        )
        .await;
        assert!(matches!(result, Err(error) if error.to_string().contains("1..=32")));
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[tokio::test]
async fn rate_limit_recovery_stops_after_three_retries() -> Result<()> {
    let dir = root("429-recovery");
    let circuit = Circuit::open(&dir, Default::default()).await?;
    let (url, requests, worker) = sequence_server(vec![(429, "limited".to_owned()); 4]).await?;
    let client = client(url, &dir, circuit.clone())
        .await?
        .with_rate_limit_recovery(true);
    assert!(
        client
            .request("proof", "fixture", &json!({}))
            .await
            .is_err()
    );
    let rows = call_rows(&client).await?;
    assert_eq!(requests.lock().unwrap().len(), 4);
    assert_eq!(rows.len(), 4);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["transport_attempt"], i + 1);
        assert_eq!(row["logical_request_id"], rows[0]["logical_request_id"]);
        if i != 0 {
            assert!(row["availability_wait_seconds"].as_f64().unwrap() >= 0.10);
        }
        assert_eq!(row["http_status"], 429);
    }
    let state = circuit.state().await?;
    assert_eq!(state.settled, 4);
    assert!(!state.latched);
    worker.await?;
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
