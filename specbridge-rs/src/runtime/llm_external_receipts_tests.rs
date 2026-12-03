use super::*;
fn root() -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    std::env::temp_dir().join(format!(
        "external-receipt-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ))
}
fn call() -> Call {
    Call {
        id: 1,
        role: "judge".into(),
        api_route: "chat_completions",
        model_requested: "fixture-model".into(),
        model_reported: None,
        started_ms: 1,
        ended_ms: None,
        status: "in_flight".into(),
        http_status: None,
        admission_wait_seconds: 0.1,
        availability_wait_seconds: 0.2,
        logical_request_id: "opaque-42".into(),
        request_bytes: 123,
        api_seconds: None,
        input_tokens: None,
        output_tokens: None,
        cost: None,
        diagnostic: None,
        transport_cause: None,
        format_attempt: None,
        transport_attempt: 1,
        format_status: None,
        parse_diagnostic: None,
        response_bytes: None,
        semantic_recovery_request: None,
        semantic_recovery_response: None,
    }
}
fn fixture() -> Result<(PathBuf, PathBuf, ExternalReceipts)> {
    let root = root();
    let output = root.join("child");
    fs::create_dir_all(&output)?;
    let store = ExternalReceipts::open(&root, &output)?;
    Ok((root, output, store))
}
#[test]
fn receipt_exists_before_fake_transport_and_terminal_survives_drop() -> Result<()> {
    let (root, _, store) = fixture()?;
    let mut row = call();
    let pending = store.create(&row)?;
    let path = store.path("opaque-42", None, 1)?;
    // Synthetic transport is invoked only after durable publication.
    let fake_transport = || -> Result<()> {
        assert_eq!(
            serde_json::from_slice::<Value>(&fs::read(&path)?)?["status"],
            "in_flight"
        );
        Ok(())
    };
    fake_transport()?;
    row.status = "api_ok".into();
    store.transition(&row)?;
    drop(pending);
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(&path)?)?["status"],
        "api_ok"
    );
    fs::remove_dir_all(root)?;
    Ok(())
}
#[test]
fn rename_delete_and_replacement_are_sticky_and_keep_unknown_accounting() -> Result<()> {
    for rename in [false, true] {
        let (root, output, store) = fixture()?;
        let pending = store.create(&call())?;
        if rename {
            fs::rename(&output, root.join("moved"))?;
        } else {
            fs::remove_dir_all(&output)?;
        }
        assert!(store.check().is_err());
        fs::create_dir(&output)?;
        assert!(store.check().is_err());
        drop(pending);
        let bytes = fs::read(store.path("opaque-42", None, 1)?)?;
        let value: Value = serde_json::from_slice(&bytes)?;
        assert_eq!(value["status"], "interrupted_unknown");
        assert_eq!(value["request_bytes"], 123);
        assert!(value["input_tokens"].is_null());
        assert!(!String::from_utf8(bytes)?.contains("raw-secret"));
        fs::remove_dir_all(root)?;
    }
    Ok(())
}
#[test]
fn two_clients_collide_parent_and_child_are_separate_and_overlap_rejected() -> Result<()> {
    let (root, output, parent) = fixture()?;
    assert!(ExternalReceipts::open(&root, &output).is_err());
    let child = root.join("child2");
    fs::create_dir(&child)?;
    let child_store = ExternalReceipts::open(&root, &child)?;
    let _pending = parent.create(&call())?;
    assert_eq!(fs::read_dir(&child_store.inner.directory)?.count(), 0);
    assert!(ExternalReceipts::open(&root, &root).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}
#[test]
fn partial_temporary_is_ignored_recovery_preserves_terminal_and_rejects_duplicate() -> Result<()> {
    let (root, _, store) = fixture()?;
    let pending = store.create(&call())?;
    fs::write(store.inner.directory.join("interrupted.tmp"), b"{partial")?;
    assert!(store.create(&call()).is_err());
    // Simulate process crash: no destructor, durable in_flight remains discoverable.
    std::mem::forget(pending);
    store.mark_interrupted()?;
    store.mark_interrupted()?;
    let value: Value = serde_json::from_slice(&fs::read(store.path("opaque-42", None, 1)?)?)?;
    assert_eq!(value["status"], "interrupted_unknown");
    fs::remove_dir_all(root)?;
    Ok(())
}
#[test]
fn format_retries_have_distinct_physical_ordinals() -> Result<()> {
    let (root, _, store) = fixture()?;
    let mut row = call();
    row.format_attempt = Some(1);
    let first = store.create(&row)?;
    row.format_attempt = Some(2);
    let second = store.create(&row)?;
    assert!(store.path("opaque-42", Some(1), 1)?.exists());
    assert!(store.path("opaque-42", Some(2), 1)?.exists());
    drop((first, second));
    fs::remove_dir_all(root)?;
    Ok(())
}
