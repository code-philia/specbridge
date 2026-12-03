use crate::interop::{TypeDesc, TypedValue};
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;
use std::path::Path;
use std::sync::OnceLock;
use std::time::Duration;
use tokio::process::Command;
use tokio::sync::Semaphore;
use tokio::time::timeout;

const PYTHON_CHECKER_CONCURRENCY: usize = 16;
static PYTHON_CHECKERS: OnceLock<Semaphore> = OnceLock::new();

/// Execute one pinned CLEVER canonical function through the repository-owned
/// Python proxy. The source is supplied explicitly so the receipt can bind the
/// exact source bytes used by the evaluator.
pub async fn evaluate_checker(
    repository: &Path,
    checker: &str,
    arguments: &[Value],
    output: &Value,
    timeout_seconds: u64,
) -> Result<bool> {
    evaluate_checker_mode(
        repository,
        checker,
        arguments,
        output,
        timeout_seconds,
        false,
        false,
        None,
    )
    .await
}

pub async fn evaluate_checker_tagged(
    repository: &Path,
    checker: &str,
    arguments: &[Value],
    output: &Value,
    timeout_seconds: u64,
) -> Result<bool> {
    evaluate_checker_mode(
        repository,
        checker,
        arguments,
        output,
        timeout_seconds,
        true,
        false,
        None,
    )
    .await
}

pub async fn evaluate_checker_interop(
    repository: &Path,
    checker: &str,
    arguments: &[Value],
    output: &Value,
    timeout_seconds: u64,
    desc: &TypeDesc,
) -> Result<bool> {
    evaluate_checker_mode(
        repository,
        checker,
        arguments,
        output,
        timeout_seconds,
        false,
        true,
        Some(desc),
    )
    .await
}

async fn evaluate_checker_mode(
    repository: &Path,
    checker: &str,
    arguments: &[Value],
    output: &Value,
    timeout_seconds: u64,
    standard_tagged: bool,
    interop_tagged: bool,
    desc: Option<&TypeDesc>,
) -> Result<bool> {
    let _permit = PYTHON_CHECKERS
        .get_or_init(|| Semaphore::new(PYTHON_CHECKER_CONCURRENCY))
        .acquire()
        .await
        .context("Python checker semaphore closed")?;
    let argument_types = desc
        .map(TypeDesc::argument_value_types)
        .transpose()?
        .map(|types| types.iter().map(|t| t.to_lean()).collect::<Vec<_>>());
    let result_type = desc
        .map(TypeDesc::result_value_type)
        .transpose()?
        .map(|t| t.to_lean());
    let request = serde_json::to_vec(&serde_json::json!({
        "checker": checker,
        "arguments": arguments,
        "output": output,
        "standard_tagged": standard_tagged,
        "interop_tagged": interop_tagged,
        "argument_types":argument_types,
        "result_type":result_type,
    }))?;
    let python = std::env::var_os("NLSPEC_CANONICAL_PYTHON").unwrap_or_else(|| "python3".into());
    let python_path = repository.join("python");
    let mut path = std::env::var_os("PYTHONPATH").unwrap_or_default();
    if !path.is_empty() {
        path.push(":");
    }
    path.push(python_path.as_os_str());
    let mut child = Command::new(python)
        .current_dir(repository)
        .env("PYTHONPATH", path)
        .args(["-m", "nlspec_canonical_proxy"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .context("spawn canonical Python checker proxy")?;
    {
        use tokio::io::AsyncWriteExt;
        child
            .stdin
            .as_mut()
            .context("checker proxy stdin unavailable")?
            .write_all(&request)
            .await?;
    }
    let output_process = timeout(
        Duration::from_secs(timeout_seconds),
        child.wait_with_output(),
    )
    .await
    .context("canonical Python checker timed out")??;
    ensure!(
        output_process.status.success(),
        "canonical Python checker exited {}: {}",
        output_process.status,
        String::from_utf8_lossy(&output_process.stderr)
    );
    let response: Value = serde_json::from_slice(&output_process.stdout)
        .context("canonical Python checker returned invalid JSON")?;
    match response.get("status").and_then(Value::as_str) {
        Some("ok") => response
            .get("accepted")
            .and_then(Value::as_bool)
            .context("checker response missing accepted"),
        Some("error") => bail!(
            "canonical Python checker failed: {}",
            response
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("unknown error")
        ),
        _ => bail!("canonical Python checker returned unknown status"),
    }
}
pub async fn evaluate_typed(
    repository: &Path,
    source: &str,
    arguments: &[Value],
    desc: &TypeDesc,
    timeout_seconds: u64,
) -> Result<TypedValue> {
    ensure!(
        !source.trim().is_empty(),
        "canonical Python source is empty"
    );
    let typed_arguments = desc.decode_arguments(arguments)?;
    let argument_types = desc
        .argument_value_types()?
        .iter()
        .map(|t| t.to_lean())
        .collect::<Vec<_>>();
    let result_type = desc.result_value_type()?;
    let request = serde_json::to_vec(&serde_json::json!({
        "source": source,
        "arguments": arguments,
        "typed_arguments":typed_arguments.iter().map(TypedValue::to_python).collect::<Vec<_>>(),
        "argument_types":argument_types,
        "result_type":result_type.to_lean(),
    }))?;
    let python = std::env::var_os("NLSPEC_CANONICAL_PYTHON").unwrap_or_else(|| "python3".into());
    let python_path = repository.join("python");
    let existing = std::env::var_os("PYTHONPATH");
    let path = match existing {
        Some(value) => {
            let mut value = value;
            value.push(":");
            value.push(python_path.as_os_str());
            value
        }
        None => python_path.into_os_string(),
    };
    let child = Command::new(python)
        .current_dir(repository)
        .env("PYTHONPATH", path)
        .args(["-m", "nlspec_canonical_proxy"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .context("spawn canonical Python proxy")?;
    let output = timeout(Duration::from_secs(timeout_seconds), async move {
        let mut child = child;
        {
            use tokio::io::AsyncWriteExt;
            let stdin = child
                .stdin
                .as_mut()
                .context("canonical proxy stdin unavailable")?;
            stdin.write_all(&request).await?;
        }
        Ok::<_, anyhow::Error>(child.wait_with_output().await?)
    })
    .await
    .context("canonical Python proxy timed out")??;
    ensure!(
        output.status.success(),
        "canonical Python proxy exited {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let response: Value = serde_json::from_slice(&output.stdout)
        .context("canonical Python proxy returned invalid JSON")?;
    match response.get("status").and_then(Value::as_str) {
        Some("ok") => TypedValue::from_python(
            &result_type,
            response
                .get("output_typed")
                .cloned()
                .context("canonical response missing typed output")?,
        ),
        Some("error") => bail!(
            "canonical Python evaluation failed: {}",
            response
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("unknown error")
        ),
        _ => bail!("canonical Python proxy returned unknown status"),
    }
}

#[cfg(test)]
mod tagged_tests {
    use super::*;
    use serde_json::json;

    #[tokio::test]
    async fn typed_canonical_call_uses_lossless_wire_and_rejects_float_as_rat() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let desc = TypeDesc::from_value_types(
            vec![crate::interop::ValueType::Rat],
            crate::interop::ValueType::Rat,
        )?;
        let half = json!({"tag":"rat","numerator":"1","denominator":"2"});
        let returned =
            evaluate_typed(&root, "def f(x):\n    return x\n", &[half], &desc, 10).await?;
        assert_eq!(
            returned.to_python(),
            json!({"tag":"rat","numerator":"1","denominator":"2"})
        );
        assert!(
            evaluate_typed(
                &root,
                "def f(x):\n    return 0.5\n",
                &[json!({"tag":"rat","numerator":"1","denominator":"2"})],
                &desc,
                10
            )
            .await
            .is_err()
        );
        let optional = TypeDesc::from_value_types(
            vec![crate::interop::ValueType::Option(Box::new(
                crate::interop::ValueType::String,
            ))],
            crate::interop::ValueType::Option(Box::new(crate::interop::ValueType::String)),
        )?;
        let some = json!({"tag":"some","value":{"tag":"string","value":"x"}});
        assert_eq!(
            evaluate_typed(
                &root,
                "def f(x):\n    return x\n",
                &[some.clone()],
                &optional,
                10
            )
            .await?
            .to_python(),
            some
        );
        let nested = TypeDesc::from_value_types(
            vec![crate::interop::ValueType::Option(Box::new(
                crate::interop::ValueType::Option(Box::new(crate::interop::ValueType::String)),
            ))],
            crate::interop::ValueType::String,
        )?;
        let nested_some = json!({"tag":"some","value":{"tag":"none"}});
        assert!(
            evaluate_typed(
                &root,
                "def f(x):\n    return 'x'\n",
                &[nested_some],
                &nested,
                10
            )
            .await
            .is_err()
        );
        Ok(())
    }

    #[tokio::test]
    async fn standard_fraction_and_float_round_trip_through_checker_proxy() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let checker = "def spec_to_python(inputs, output):\n    return inputs[0] == Fraction(1, 2) and output == 0.5\n";
        let half = json!({"type":"fraction","numerator":"1","denominator":"2"});
        let third = json!({"type":"fraction","numerator":"1","denominator":"3"});
        let output = json!({"type":"float","value":"0x1.0000000000000p-1"});
        assert!(evaluate_checker_tagged(&root, checker, &[half], &output, 10).await?);
        assert!(!evaluate_checker_tagged(&root, checker, &[third], &output, 10).await?);
        Ok(())
    }
}

#[cfg(test)]
mod checker_integration_tests {
    use super::*;

    #[tokio::test]
    async fn rust_checker_proxy_returns_one_response_and_preserves_errors() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let checker = "def spec_to_python(inputs, output):\n    return inputs[0] == output\n";
        assert!(
            evaluate_checker(
                &repository,
                checker,
                &[serde_json::json!(3)],
                &serde_json::json!(3),
                5
            )
            .await
            .unwrap()
        );
        assert!(
            !evaluate_checker(
                &repository,
                checker,
                &[serde_json::json!(3)],
                &serde_json::json!(4),
                5
            )
            .await
            .unwrap()
        );
        let error = evaluate_checker(
            &repository,
            "import os\ndef spec_to_python(inputs, output):\n    return True\n",
            &[serde_json::json!(3)],
            &serde_json::json!(3),
            5,
        )
        .await
        .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("checker imports are unsupported")
        );
        let builtins_checker = "def spec_to_python(inputs, output):\n    return type(output) is int and repr(output) == inputs[0]\n";
        assert!(
            evaluate_checker(
                &repository,
                builtins_checker,
                &[serde_json::json!("5")],
                &serde_json::json!(5),
                5
            )
            .await
            .unwrap()
        );
        assert!(
            !evaluate_checker(
                &repository,
                builtins_checker,
                &[serde_json::json!("5")],
                &serde_json::json!(6),
                5
            )
            .await
            .unwrap()
        );
    }
}
