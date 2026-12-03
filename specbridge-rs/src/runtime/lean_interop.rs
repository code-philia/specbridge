//! Explicit Lean execution adapter, with preparation separated from execution.
//!
//! `prepare` only generates text. Its `source` is **trusted executable Lean**:
//! imports, elaborators, `#eval`, native code and IO can execute arbitrary code.
//! Name/type/literal validation prevents data arguments becoming source syntax;
//! it does not sandbox that source or authenticate a result from hostile code.
//! `run` is opt-in, uses the existing process supervisor, and never discovers a
//! toolchain, reads credentials, invokes a model, or changes the process cwd.

use crate::interop::{
    ValueType,
    literal::python_to_lean,
    value::{RawValue, TypedValue},
};
use crate::runtime::process::{self, ProcessLimits, ProcessOutcome, ProcessSpec};
use anyhow::{Context, Result, bail, ensure};
use std::{
    ffi::OsString,
    fs::OpenOptions,
    io::Write,
    path::{Path, PathBuf},
};

/// One complete stdout line has this prefix followed immediately by compact JSON.
/// This is framing, not an authenticity token; trusted source can print it too.
pub const RESULT_MARKER: &str = "__NLSPEC_LEAN_RESULT_V1__:";

/// A syntactically validated signature, not a claim of Lean elaboration success.
#[derive(Debug, Clone)]
pub struct LeanFunction {
    qualified_name: String,
    parameters: Vec<ValueType>,
    result: ValueType,
}

impl LeanFunction {
    pub fn new(
        qualified_name: impl Into<String>,
        parameters: Vec<ValueType>,
        result: ValueType,
    ) -> Result<Self> {
        let qualified_name = qualified_name.into();
        validate_name(&qualified_name)?;
        ensure!(parameters.len() <= 4096, "too many Lean parameters");
        for typ in parameters.iter().chain(std::iter::once(&result)) {
            validate_type(typ)?;
        }
        Ok(Self {
            qualified_name,
            parameters,
            result,
        })
    }

    pub fn qualified_name(&self) -> &str {
        &self.qualified_name
    }
    pub fn parameters(&self) -> &[ValueType] {
        &self.parameters
    }
    pub fn result(&self) -> &ValueType {
        &self.result
    }
}

/// Purely prepared source. No process is started until `run` is awaited.
#[derive(Debug, Clone)]
pub struct PreparedLeanCall {
    source: String,
    result_type: ValueType,
}

/// Both diagnostics/process status and the typed decoding result are retained.
/// A value is returned only after a successful exit with complete stdout capture.
#[derive(Debug)]
pub struct LeanCallOutput {
    pub outcome: ProcessOutcome,
    pub value: Result<TypedValue>,
}

impl PreparedLeanCall {
    /// `source` must be trusted as executable code, including its imports. The
    /// separately supplied import names and function name use a restricted ASCII
    /// qualified-name grammar; escaped components avoid Lean keyword injection.
    /// Arguments must match the signature exactly, with no coercion or truncation.
    pub fn prepare(
        source: &str,
        user_imports: &[String],
        function: &LeanFunction,
        args: &[TypedValue],
    ) -> Result<Self> {
        ensure!(
            source.len() <= 16 * 1024 * 1024,
            "Lean source exceeds 16 MiB"
        );
        ensure!(user_imports.len() <= 4096, "too many imports");
        ensure!(
            args.len() == function.parameters.len(),
            "Lean argument count mismatch"
        );
        let mut runner = String::from("import Lean\nimport Std\nimport Init.Data.Rat.Basic\n");
        for import in user_imports {
            validate_name(import)?;
            runner.push_str(&format!("import {}\n", escaped_name(import)));
        }
        runner.push('\n');
        runner.push_str(source);
        runner.push_str("\n\n");
        runner.push_str(LEAN_HELPERS);
        let mut call = format!("_root_.{}", escaped_name(function.qualified_name()));
        for (index, (arg, expected)) in args.iter().zip(&function.parameters).enumerate() {
            ensure!(
                arg.value_type() == expected,
                "Lean argument {index} type mismatch"
            );
            call.push_str(&format!(" ({})", argument(arg.raw(), expected)?));
            ensure!(
                call.len() <= 16 * 1024 * 1024,
                "Lean arguments exceed 16 MiB"
            );
        }
        let encoder = encoder(&function.result);
        runner.push_str(&format!(
            "\n#eval do\n  let result : {} := ({call})\n  let wire : Lean.Json := ({encoder}) result\n  IO.println (\"{RESULT_MARKER}\" ++ wire.compress)\n",
            function.result.to_lean(),
        ));
        ensure!(
            runner.len() <= 32 * 1024 * 1024,
            "Lean runner exceeds 32 MiB"
        );
        Ok(Self {
            source: runner,
            result_type: function.result.clone(),
        })
    }

    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn result_type(&self) -> &ValueType {
        &self.result_type
    }

    /// Execute the explicitly supplied program with prefix arguments followed by
    /// the absolute runner path. For example: executable `lake`, arguments
    /// `["env", "lean"]`. The current cwd is inherited: ProcessSpec has no cwd.
    /// To choose a Lake project, the caller can explicitly supply Lake's `-d`
    /// argument or arrange the working directory outside this API. We never
    /// mutate the process-global cwd or interpolate shell commands.
    ///
    /// The caller supplies a unique absolute `.lean` path in a directory it
    /// controls. `create_new` refuses existing files/symlinks. The file is removed
    /// on completion, write/spawn failure, and future cancellation. Dropping the
    /// wait future delegates child kill/reaping to the process supervisor; file
    /// deletion itself is synchronous and may precede asynchronous reaping.
    /// This API provides neither a sandbox nor a machine-wide admission gate.
    pub async fn run(
        &self,
        executable: impl Into<PathBuf>,
        args: &[OsString],
        runner_path: impl AsRef<Path>,
        limits: ProcessLimits,
    ) -> Result<LeanCallOutput> {
        let runner_path = runner_path.as_ref();
        ensure!(runner_path.is_absolute(), "runner path must be absolute");
        ensure!(
            runner_path.extension().is_some_and(|ext| ext == "lean"),
            "runner must have .lean extension"
        );
        let mut spec = ProcessSpec::new(executable, limits).map_err(anyhow::Error::msg)?;
        for arg in args {
            spec = spec.arg(arg.clone());
        }
        spec = spec.arg(runner_path.as_os_str());
        // No await between successful creation and installation of the guard.
        // Bounded local writes are synchronous to avoid cancellation races in
        // tokio::fs's detached blocking operations.
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(runner_path)
            .with_context(|| format!("create unique Lean runner {}", runner_path.display()))?;
        let guard = RunnerFile(runner_path.to_owned());
        file.write_all(self.source.as_bytes())
            .context("write Lean runner")?;
        file.flush().context("flush Lean runner")?;
        drop(file);
        let outcome = process::spawn(spec).wait().await;
        let value = self.decode_outcome(&outcome);
        drop(guard);
        Ok(LeanCallOutput { outcome, value })
    }

    /// Decode a supervised outcome without executing anything. Compiler messages
    /// may surround the marker, but exactly one marker line is required,
    /// starting with the prefix and containing exactly one JSON value.
    pub fn decode_outcome(&self, outcome: &ProcessOutcome) -> Result<TypedValue> {
        let ProcessOutcome::Exited { status, output } = outcome else {
            bail!("Lean process did not exit normally: {outcome:?}");
        };
        ensure!(
            status.success(),
            "Lean process exited unsuccessfully: {status}"
        );
        let stdout = output.stdout();
        ensure!(
            !stdout.truncated() && stdout.eof(),
            "Lean stdout capture is incomplete"
        );
        let text = std::str::from_utf8(stdout.bytes()).context("Lean stdout is not UTF-8")?;
        decode_marker(text, &self.result_type)
    }
}

struct RunnerFile(PathBuf);
impl Drop for RunnerFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn validate_name(name: &str) -> Result<()> {
    ensure!(
        !name.is_empty() && name.len() <= 4096,
        "invalid Lean qualified name length"
    );
    ensure!(
        name.split('.').all(|part| {
            let mut chars = part.chars();
            matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        }),
        "invalid Lean qualified name: {name:?}"
    );
    Ok(())
}

fn escaped_name(name: &str) -> String {
    name.split('.')
        .map(|part| format!("«{part}»"))
        .collect::<Vec<_>>()
        .join(".")
}

// Bound programmatic trees before calling the interop recursive renderer.
fn validate_type(typ: &ValueType) -> Result<()> {
    let mut pending = vec![(typ, 1)];
    let mut nodes = 0;
    while let Some((typ, depth)) = pending.pop() {
        nodes += 1;
        ensure!(
            depth <= 64 && nodes <= 4096,
            "Lean value type exceeds resource limits"
        );
        match typ {
            ValueType::List(t) | ValueType::Array(t) | ValueType::Option(t) => {
                pending.push((t, depth + 1))
            }
            ValueType::Product(a, b) | ValueType::HashMap(a, b) => {
                pending.push((a, depth + 1));
                pending.push((b, depth + 1));
            }
            _ => (),
        }
    }
    typ.check_limits(crate::interop::TypeLimits::default())?;
    typ.validate_codec()?;
    ValueType::parse(&typ.to_lean())?;
    let mut pending = vec![typ];
    while let Some(typ) = pending.pop() {
        match typ {
            ValueType::HashMap(a, b) => {
                ensure!(hashable_key(a), "unsupported HashMap key type");
                pending.extend([a.as_ref(), b.as_ref()]);
            }
            ValueType::Product(a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            ValueType::List(t) | ValueType::Array(t) | ValueType::Option(t) => pending.push(t),
            _ => (),
        }
    }
    Ok(())
}

fn hashable_key(typ: &ValueType) -> bool {
    match typ {
        ValueType::Float | ValueType::List(_) | ValueType::Array(_) | ValueType::HashMap(..) => {
            false
        }
        ValueType::Option(t) => hashable_key(t),
        ValueType::Product(a, b) => hashable_key(a) && hashable_key(b),
        _ => true,
    }
}

const MAX_ARGUMENT_SOURCE_BYTES: usize = 1024 * 1024;
const MAX_COLLECTION_ITEMS: usize = 65_536;

fn argument(raw: &RawValue, typ: &ValueType) -> Result<String> {
    use RawValue as R;
    use ValueType as T;
    let expr = match (raw, typ) {
        // Decimal Float literals lose the sign of -0.0 and may round differently.
        (R::Float(v), _) => format!("Float.ofBits ({} : UInt64)", v.get().to_bits()),
        (R::Rat(v), _) => format!("mkRat ({}) ({})", v.numer(), v.denom()),
        (R::Fin(v), _) => format!("⟨{v}, by decide⟩"),
        (R::List(items), T::List(t)) | (R::Array(items), T::Array(t)) => {
            ensure!(
                items.len() <= MAX_COLLECTION_ITEMS,
                "too many Lean collection elements"
            );
            let mut text = String::from(if matches!(typ, T::Array(_)) {
                "#["
            } else {
                "["
            });
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    text.push_str(", ");
                }
                text.push_str(&argument(item, t)?);
                ensure!(
                    text.len() <= MAX_ARGUMENT_SOURCE_BYTES,
                    "Lean argument exceeds 1 MiB"
                );
            }
            text.push(']');
            text
        }
        (R::Option(None), _) => "none".to_owned(),
        (R::Option(Some(v)), T::Option(t)) => format!("some ({})", argument(v, t)?),
        (R::Product(a, b), T::Product(ta, tb)) => {
            format!("({}, {})", argument(a, ta)?, argument(b, tb)?)
        }
        (R::HashMap(entries), T::HashMap(k, v)) => {
            ensure!(
                entries.len() <= MAX_COLLECTION_ITEMS,
                "too many Lean map entries"
            );
            let mut text = String::from("Std.HashMap.ofList [");
            for (index, (key, value)) in entries.iter().enumerate() {
                if index > 0 {
                    text.push_str(", ");
                }
                text.push('(');
                text.push_str(&argument(key, k)?);
                text.push_str(", ");
                text.push_str(&argument(value, v)?);
                text.push(')');
                ensure!(
                    text.len() <= MAX_ARGUMENT_SOURCE_BYTES,
                    "Lean argument exceeds 1 MiB"
                );
            }
            text.push(']');
            text
        }
        _ => python_to_lean(&TypedValue::new(typ.clone(), raw.clone())?)?,
    };
    let output = format!("({expr} : {})", typ.to_lean());
    ensure!(
        output.len() <= MAX_ARGUMENT_SOURCE_BYTES,
        "Lean argument exceeds 1 MiB"
    );
    Ok(output)
}

/// One exact, type-annotated data expression suitable for a Lean proposition.
/// Float uses `ofBits`, retaining negative zero and every finite bit pattern.
pub fn typed_argument(value: &TypedValue) -> Result<String> {
    argument(value.raw(), value.value_type())
}

fn encoder(typ: &ValueType) -> String {
    use ValueType::*;
    let tag = |name: &str, fields: &str| format!("NlspecRuntimeWire.tag \"{name}\" [{fields}]");
    let val = |name: &str, expr: &str| tag(name, &format!("(\"value\", {expr})"));
    let expr = match typ {
        Nat | Int => val("int", "Lean.Json.str (toString x)"),
        UInt8 => val("int", "Lean.Json.str (toString x.toNat)"),
        Fin(_) => val("int", "Lean.Json.str (toString x.val)"),
        Rat => tag(
            "rat",
            "(\"numerator\", Lean.Json.str (toString x.num)), (\"denominator\", Lean.Json.str (toString x.den))",
        ),
        Float => tag(
            "float",
            "(\"bits\", Lean.Json.str (NlspecRuntimeWire.hex64 x.toBits))",
        ),
        Bool => val("bool", "Lean.Json.bool x"),
        Char => val("char", "Lean.Json.str (String.singleton x)"),
        String => val("string", "Lean.Json.str x"),
        Unit => tag("unit", ""),
        List(t) => tag(
            "list",
            &format!(
                "(\"items\", Lean.Json.arr ((x.map ({})).toArray))",
                encoder(t)
            ),
        ),
        Array(t) => tag(
            "list",
            &format!("(\"items\", Lean.Json.arr (x.map ({})))", encoder(t)),
        ),
        Option(t) => format!(
            "match x with | none => {} | some y => {}",
            tag("none", ""),
            val("some", &format!("({}) y", encoder(t)))
        ),
        Product(a, b) => tag(
            "tuple",
            &format!(
                "(\"items\", Lean.Json.arr #[({}) x.fst, ({}) x.snd])",
                encoder(a),
                encoder(b)
            ),
        ),
        HashMap(k, v) => tag(
            "dict",
            &format!(
                "(\"entries\", Lean.Json.arr ((x.toList.map (fun p => Lean.Json.arr #[({}) p.fst, ({}) p.snd])).toArray))",
                encoder(k),
                encoder(v)
            ),
        ),
    };
    format!("fun (x : {}) => {expr}", typ.to_lean())
}

fn decode_marker(text: &str, typ: &ValueType) -> Result<TypedValue> {
    ensure!(
        text.lines()
            .filter(|line| line.starts_with(RESULT_MARKER))
            .count()
            == 1,
        "expected exactly one Lean result marker line"
    );
    let payload = text
        .lines()
        .find_map(|line| line.strip_prefix(RESULT_MARKER))
        .context("Lean result marker must start a stdout line")?;
    let wire = serde_json::from_str(payload).context("invalid Lean result JSON")?;
    TypedValue::from_python(typ, wire).context("Lean result does not match declared type")
}

// APIs verified by reading installed Lean sources (never by starting Lean):
// Init/Data/Float.lean: Float.ofBits/toBits; Init/Data/Rat/Basic.lean: num/den;
// Lean/Data/Json/Basic.lean: mkObj/str/bool/arr; Std/Data/HashMap/Basic.lean: toList.
// Arithmetic extraction always emits exactly sixteen nibbles, including zeros.
const LEAN_HELPERS: &str = r#"
namespace NlspecRuntimeWire
private def digit (n : Nat) : String :=
  match n with
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3"
  | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7"
  | 8 => "8" | 9 => "9" | 10 => "a" | 11 => "b"
  | 12 => "c" | 13 => "d" | 14 => "e" | _ => "f"
def hex64 (bits : UInt64) : String :=
  (List.range 16).foldl (fun acc i =>
    acc ++ digit ((bits.toNat / (16 ^ (15 - i))) % 16)) ""
def tag (name : String) (fields : List (String × Lean.Json)) : Lean.Json :=
  Lean.Json.mkObj (("tag", Lean.Json.str name) :: fields)
end NlspecRuntimeWire
"#;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interop::{FiniteFloat, literal::lean_to_value};
    use serde_json::json;

    fn prepared(result: ValueType) -> PreparedLeanCall {
        PreparedLeanCall::prepare(
            "",
            &[],
            &LeanFunction::new("Example.f", vec![], result).unwrap(),
            &[],
        )
        .unwrap()
    }

    #[test]
    fn reject_injection_arity_and_type_mismatch_without_execution() {
        for name in ["", "A..f", "f\n#eval 1", "A.f;", "«f»", ".f", "A./-x-/f"] {
            assert!(LeanFunction::new(name, vec![], ValueType::Nat).is_err());
        }
        let f = LeanFunction::new("A.end'", vec![ValueType::Nat], ValueType::Nat).unwrap();
        assert!(PreparedLeanCall::prepare("", &[], &f, &[]).is_err());
        let wrong = lean_to_value("-1", ValueType::Int).unwrap();
        assert!(PreparedLeanCall::prepare("", &[], &f, &[wrong]).is_err());
        assert!(PreparedLeanCall::prepare("", &["Mathlib\n#eval 0".into()], &f, &[]).is_err());
        let arg = lean_to_value("7", ValueType::Nat).unwrap();
        let p = PreparedLeanCall::prepare("-- trusted", &["Mathlib".into()], &f, &[arg]).unwrap();
        assert!(p.source().contains("_root_.«A».«end'»"));
        assert!(p.source().contains("import «Mathlib»"));
    }

    #[test]
    fn recursive_source_generation_preserves_exact_numbers_and_escapes() {
        let typ = ValueType::parse("Std.HashMap String (Array (Option (Rat × Fin 7)))").unwrap();
        let arg = lean_to_value(
            "Std.HashMap.ofList [(\"a\\n\\\"\", #[some (1/3, 6), none])]",
            typ.clone(),
        )
        .unwrap();
        let f = LeanFunction::new("Example.f", vec![typ.clone()], typ).unwrap();
        let p = PreparedLeanCall::prepare("-- trusted", &[], &f, &[arg]).unwrap();
        for fragment in [
            "mkRat (1) (3)",
            "⟨6, by decide⟩",
            "x.num",
            "x.den",
            "x.toList.map",
            "Lean.Json.arr",
            "a\\n\\\"",
        ] {
            assert!(p.source().contains(fragment), "missing {fragment}");
        }
        let float = TypedValue::new(
            ValueType::Float,
            RawValue::Float(FiniteFloat::new(-0.0).unwrap()),
        )
        .unwrap();
        assert!(
            argument(float.raw(), float.value_type())
                .unwrap()
                .contains("9223372036854775808")
        );
        assert!(
            prepared(ValueType::Float)
                .source()
                .contains("hex64 x.toBits")
        );
    }

    #[test]
    fn marker_is_unique_strict_typed_json() {
        let valid = format!(
            "diagnostic\n{RESULT_MARKER}{{\"tag\":\"int\",\"value\":\"123456789012345678901234567890\"}}\n"
        );
        assert!(decode_marker(&valid, &ValueType::Nat).is_ok());
        for invalid in [
            String::new(),
            format!("{valid}{valid}"),
            format!("{RESULT_MARKER}{{}}"),
            format!("{RESULT_MARKER}{{\"tag\":\"int\",\"value\":\"-1\"}}"),
            format!("{RESULT_MARKER}{{\"tag\":\"unit\"}} trailing"),
        ] {
            assert!(decode_marker(&invalid, &ValueType::Nat).is_err());
        }
        assert!(decode_marker(&format!("prefix{RESULT_MARKER}{{}}"), &ValueType::Nat).is_err());
        let string_with_marker = format!(
            "{RESULT_MARKER}{{\"tag\":\"string\",\"value\":{}}}",
            serde_json::to_string(RESULT_MARKER).unwrap()
        );
        assert!(decode_marker(&string_with_marker, &ValueType::String).is_ok());
        assert!(
            decode_marker(
                &format!("{RESULT_MARKER}{{}}\n{RESULT_MARKER}{{}}"),
                &ValueType::Nat,
            )
            .is_err()
        );
        assert!(
            decode_marker(
                &format!(
                    "{RESULT_MARKER}{}",
                    json!({"tag":"float","bits":"7ff0000000000000"})
                ),
                &ValueType::Float
            )
            .is_err()
        );
    }

    #[cfg(unix)]
    mod mock_transport {
        //! Mock executable transport tests; NOT real Lean end-to-end tests.
        use super::*;
        use std::{
            sync::atomic::{AtomicU64, Ordering},
            time::Duration,
        };
        static NEXT: AtomicU64 = AtomicU64::new(0);
        struct Dir(PathBuf);
        impl Dir {
            fn new() -> Self {
                let path = std::env::temp_dir().join(format!(
                    "nlspec-lean-mock-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                std::fs::create_dir(&path).unwrap();
                Self(path)
            }
            fn runner(&self) -> PathBuf {
                self.0.join("unique runner.lean")
            }
        }
        impl Drop for Dir {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        fn limits(cap: usize) -> ProcessLimits {
            ProcessLimits::new(Duration::from_secs(2), Duration::from_millis(100), cap).unwrap()
        }
        async fn mock(p: &PreparedLeanCall, dir: &Dir, script: &str, cap: usize) -> LeanCallOutput {
            p.run(
                "/bin/sh",
                &[
                    OsString::from("-c"),
                    OsString::from(script),
                    OsString::from("mock-lean"),
                ],
                dir.runner(),
                limits(cap),
            )
            .await
            .unwrap()
        }

        #[tokio::test]
        async fn mock_transport_success_cleanup_and_typed_decode() {
            let dir = Dir::new();
            let p = prepared(ValueType::parse("List (Option (Int × Fin 3))").unwrap());
            let wire = json!({"tag":"list","items":[{"tag":"some","value":{"tag":"tuple","items":[{"tag":"int","value":"-99999999999999999999999"},{"tag":"int","value":"2"}]}},{"tag":"none"}]});
            let script = format!(
                "test -f \"$1\" || exit 9; printf '%s\\n' 'diagnostic' '{RESULT_MARKER}{wire}'"
            );
            let output = mock(&p, &dir, &script, 8192).await;
            assert_eq!(output.value.unwrap().to_python(), wire);
            assert!(!dir.runner().exists());
        }

        #[tokio::test]
        async fn mock_transport_rejects_nonzero_truncated_duplicate_and_bad_type() {
            let p = prepared(ValueType::Nat);
            let wire =
                format!("printf '%s\\n' '{RESULT_MARKER}{{\"tag\":\"int\",\"value\":\"4\"}}'");
            for (script, cap) in [
                (format!("{wire}; exit 7"), 4096),
                (wire.clone(), 8),
                (format!("{wire}; {wire}"), 4096),
                (
                    format!("printf '%s\\n' '{RESULT_MARKER}{{\"tag\":\"int\",\"value\":\"-1\"}}'"),
                    4096,
                ),
            ] {
                let dir = Dir::new();
                let output = mock(&p, &dir, &script, cap).await;
                assert!(output.value.is_err());
                assert!(!dir.runner().exists());
            }
        }

        #[tokio::test]
        async fn mock_transport_timeout_and_cancel_cleanup() {
            let dir = Dir::new();
            let p = prepared(ValueType::Nat);
            let short =
                ProcessLimits::new(Duration::from_millis(50), Duration::from_millis(50), 1024)
                    .unwrap();
            let output = p
                .run(
                    "/bin/sh",
                    &[
                        "-c".into(),
                        "while :; do :; done".into(),
                        "mock-lean".into(),
                    ],
                    dir.runner(),
                    short,
                )
                .await
                .unwrap();
            assert!(matches!(output.outcome, ProcessOutcome::TimedOut { .. }));
            assert!(output.value.is_err());
            assert!(!dir.runner().exists());

            let path = dir.runner();
            let task_path = path.clone();
            let task = tokio::spawn(async move {
                p.run(
                    "/bin/sh",
                    &[
                        "-c".into(),
                        "while :; do :; done".into(),
                        "mock-lean".into(),
                    ],
                    task_path,
                    limits(1024),
                )
                .await
            });
            tokio::time::timeout(Duration::from_secs(1), async {
                while !path.exists() {
                    tokio::task::yield_now().await;
                }
            })
            .await
            .unwrap();
            task.abort();
            assert!(task.await.unwrap_err().is_cancelled());
            assert!(!path.exists());
            // ProcessHandle delegates asynchronous kill/reap to its supervisor.
            // The process module separately tests that reaping contract.
        }

        #[tokio::test]
        async fn mock_transport_create_new_and_spawn_failure() {
            let dir = Dir::new();
            let p = prepared(ValueType::Nat);
            std::fs::write(dir.runner(), "keep me").unwrap();
            assert!(
                p.run("/bin/sh", &[], dir.runner(), limits(1024))
                    .await
                    .is_err()
            );
            assert_eq!(std::fs::read_to_string(dir.runner()).unwrap(), "keep me");
            std::fs::remove_file(dir.runner()).unwrap();
            let output = p
                .run(
                    dir.0.join("missing-executable"),
                    &[],
                    dir.runner(),
                    limits(1024),
                )
                .await
                .unwrap();
            assert!(matches!(output.outcome, ProcessOutcome::Error(_)));
            assert!(output.value.is_err());
            assert!(!dir.runner().exists());
        }
    }
}
