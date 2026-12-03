//! Explicit zero-API integration test of the production point proof pipeline.
//! Run: cargo test --manifest-path specbridge-rs/Cargo.toml --lib generated_point_proofs_real_lean -- --ignored --nocapture
use super::super::lean_repl::{LeanReplLimits, LeanReplPool};
use super::*;

#[test]
#[ignore = "requires local Lean toolchain; no model/API"]
fn typed_point_proposition_elaborates_in_real_lean() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../clever/src/lean4");
    let desc = TypeDesc::from_value_types(
        vec![crate::interop::ValueType::Rat],
        crate::interop::ValueType::Rat,
    )?;
    let point = Point {
        arguments: vec![json!({"type":"fraction","numerator":"1","denominator":"2"})],
        output: json!({"type":"fraction","numerator":"1","denominator":"2"}),
    };
    let proposition = point.typed_proposition(&desc)?;
    let source = format!(
        "import Imports.AllImports\ndef problem_spec (f : Rat → Rat) (x : Rat) : Prop := f x = x\n#check ({proposition})\n"
    );
    let path = std::env::temp_dir().join(format!(
        "specbridge-typed-point-{}.lean",
        std::process::id()
    ));
    std::fs::write(&path, source)?;
    let result = std::process::Command::new("lake")
        .args(["env", "lean"])
        .arg(&path)
        .current_dir(project)
        .output()?;
    let _ = std::fs::remove_file(&path);
    ensure!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}

fn reference(project: &Path, id: u64) -> Result<String> {
    let roots = crate::datasets::RepositoryRoots::new(
        project.join("clever/CleverDataset"),
        project.join("clever-improving/CleverDataset/ImprovedMickey"),
        project.join("verina"),
    );
    crate::datasets::load_improved_private_reference(&roots, &format!("clever_{id}"))
}

#[test]
fn v35_receipt_binding_rejects_v34_same_point_with_different_journal_number() {
    let source = "def problem_spec (implementation: String → String) (string: String) := True";
    let point = json!({"arguments":["a"],"output":"a"});
    let dummy = "dummy-proposition";
    let v34 = json!({
        "schema":"rust-native-point-proof/v1", "artifact":"point-7-10.result.json",
        "point":point, "source":source, "support":["import CleverImports"], "dummy":false,
        "truth":true, "status":"proven", "attempts":[{"positive":true,"proposition":"ordinary-proposition","name":"nlspec_checked_1"}]
    });
    let v35 = json!({
        "schema":"rust-native-point-proof/v1", "artifact":"point-7-11.result.json",
        "point":point, "source":source, "support":["import CleverImports"], "dummy":true,
        "truth":true, "status":"proven", "attempts":[{"positive":true,"proposition":dummy,"name":"nlspec_checked_2"}]
    });
    let is_v35 = |receipt: &Value| {
        receipt["dummy"] == true
            && receipt["point"] == point
            && receipt["source"] == source
            && receipt["attempts"][0]["proposition"] == dummy
    };
    assert_ne!(v34["artifact"], v35["artifact"]);
    assert!(!is_v35(&v34), "v34 ok receipt must not satisfy v35 binding");
    assert!(is_v35(&v35));
}

#[tokio::test]
#[ignore = "requires local Lean/Mathlib; no model/API"]
async fn paper_checks_only_the_requested_concrete_testcase() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    let work = project.join(format!(
        "tmp/paper-case-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    tokio::fs::create_dir_all(&work).await?;
    let checker = LeanChecker {
        project,
        work: &work,
        lean_path: &work,
        one_shot_checks: true,
        counter: &AtomicU64::new(0),
        lean: &MachineGate::lean(Some(16)).await?,
        circuit: None,
        check_cache: &std::sync::Mutex::new(HashMap::new()),
        point_cache: &PointCache::default(),
        lean_repl: &tokio::sync::OnceCell::new(),
    };
    // A cross-input predicate distinguishes a constant dummy from universal
    // quantification over functions agreeing only at x.
    let source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f (x + 1) = 0";
    let support = [];
    for (output, positive, passed) in [(0, true, true), (1, false, true), (1, true, false)] {
        let point = Point {
            arguments: vec![json!(0)],
            output: json!(output),
        };
        let outcome = checker
            .point_truth_mode(&support, source, &point, Some(positive))
            .await?;
        let (proved, receipt) = match outcome {
            DeterministicPoint::Proven(polarity, _, receipt) => {
                assert_eq!(polarity, positive);
                (true, receipt)
            }
            DeterministicPoint::Unresolved(audit) => (false, audit.artifact),
        };
        let audit: Value = serde_json::from_slice(&tokio::fs::read(receipt).await?)?;
        assert_eq!(proved, passed, "{audit:#}");
        let attempts = audit["attempts"].as_array().context("recorded attempts")?;
        assert_eq!(attempts.len(), 1);
        assert_eq!(
            attempts[0]["proposition"],
            point.dummy_proposition(positive)?
        );
        assert_eq!(attempts[0]["positive"], positive);
    }
    println!("paper testcase receipts: {}", work.display());
    Ok(())
}

#[tokio::test]
#[ignore = "requires the local Lean/Mathlib toolchain; no model/API/credentials"]
async fn generated_point_proofs_real_lean() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    // Fresh artifacts on every invocation; never overwrite historical evidence.
    let work = project.join(format!(
        "tmp/generated-point-proof-regression-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    let lean_path = work.join("support");
    tokio::fs::create_dir_all(&lean_path).await?;
    let lean = MachineGate::lean(Some(16)).await?;
    let compile = ProcessSpec::new(
        "lake",
        ProcessLimits::new(Duration::from_secs(60), Duration::from_secs(2), 262144)
            .map_err(anyhow::Error::msg)?,
    )
    .map_err(anyhow::Error::msg)?
    .arg("-d")
    .arg(project)
    .arg("env")
    .arg("lean")
    .arg("-R")
    .arg(project.join("clever-improving"))
    .arg("-o")
    .arg(lean_path.join("CleverImports.olean"))
    .arg(project.join("clever-improving/CleverImports.lean"))
    .own_process_group();
    let compiled = spawn_admitted(compile, lean.acquire().await?).wait().await;
    ensure!(
        matches!(compiled, ProcessOutcome::Exited { status, .. } if status.success()),
        "local CleverImports compilation failed: {compiled:?}"
    );
    tokio::fs::create_dir_all(lean_path.join("CleverDataset/ImprovedMickey")).await?;
    tokio::fs::copy(
        project.join("clever-improving/.lake/build/lib/lean/CleverImports.olean"),
        lean_path.join("CleverImports.olean"),
    )
    .await?;
    tokio::fs::copy(
        project.join(
            "clever-improving/.lake/build/lib/lean/CleverDataset/ImprovedMickey/Problem10.olean",
        ),
        lean_path.join("CleverDataset/ImprovedMickey/Problem10.olean"),
    )
    .await?;
    let counter = AtomicU64::new(0);
    let check_cache = std::sync::Mutex::new(HashMap::new());
    let point_cache = PointCache::default();
    let lean_repl = tokio::sync::OnceCell::new();
    let checker = LeanChecker {
        project,
        work: &work,
        lean_path: &lean_path,
        one_shot_checks: false,
        counter: &counter,
        lean: &lean,
        circuit: None,
        check_cache: &check_cache,
        point_cache: &point_cache,
        lean_repl: &lean_repl,
    };
    let v34_source = r#"def problem_spec
-- function signature
(implementation: String → String)
-- inputs
(string: String) :=
-- spec
let spec (result: String) :=
is_palindrome result ∧
result.length ≥ string.length ∧
string.isPrefixOf result ∧
-- comprehensive check that the result is the shortest palindrome
(∀ (possible_palindrome: String),
string.isPrefixOf possible_palindrome →
is_palindrome possible_palindrome →
result.length ≤ possible_palindrome.length);
-- program termination
∃ result, implementation string = result ∧
spec result"#;
    let v34_support = vec![
        "import CleverImports".to_owned(),
        "import CleverDataset.ImprovedMickey.Problem10".to_owned(),
    ];
    for (arguments, output, polarity) in [
        (vec![json!("a")], json!("a"), true),
        (vec![json!("aa")], json!("aa"), true),
        (vec![json!("")], json!(""), true),
        (vec![json!("a")], json!(""), false),
        (vec![json!("aa")], json!("aaa"), false),
        (vec![json!("")], json!("a"), false),
    ] {
        let point = Point { arguments, output };
        let outcome = checker
            .point_truth_mode(&v34_support, v34_source, &point, Some(polarity))
            .await?;
        let (actual, receipt) = match outcome {
            DeterministicPoint::Proven(actual, _, receipt) => (actual, receipt),
            DeterministicPoint::Unresolved(audit) => {
                anyhow::bail!("v34 point unresolved: {}", audit.artifact.display())
            }
        };
        ensure!(actual == polarity, "v34 point polarity mismatch");
        let audit: Value = serde_json::from_slice(&tokio::fs::read(receipt).await?)?;
        let rendered = audit.to_string();
        ensure!(
            !rendered.contains("sorryAx") && !rendered.contains("admitAx"),
            "forbidden axiom in receipt: {rendered}"
        );
    }
    let nat = r#"
private def nat_pre (n : Nat) : Prop := n > 0
private def nat_post (n r : Nat) : Prop := r = n + 1
def problem_spec (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ _ : nat_pre n, nat_post n (f n)
"#;
    let string = r#"
private abbrev string_pre (s : String) : Prop := s.length > 0
private def string_post (s r : String) : Prop := r.toList = s.toList.reverse
def problem_spec (f : String → String) (s : String) : Prop :=
  ∀ _ : string_pre s, string_post s (f s)
"#;
    let list = r#"
private def list_pre (xs : List Nat) : Prop := xs.length > 0
private def list_post (xs ys : List Nat) : Prop := ys = xs.reverse
def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop :=
  ∀ _ : list_pre xs, list_post xs (f xs)
"#;
    let higher_order = r#"
private def higher_post (f : Nat → Nat) : Prop := f 1 = 0
def problem_spec (f : Nat → Nat) (_ : Nat) : Prop := higher_post f
"#;
    // These contracts exercise dependent proof erasure without relying on saved
    // run artifacts, finite approximations, or a reference-specific proof script.
    let dependent = r#"
def problem_spec (f : Nat → List Nat) (n : Nat) : Prop :=
  (f n).length = n ∧ ∀ i (h : i < (f n).length), (f n).get ⟨i, h⟩ = i
"#;
    let higher_dependent = r#"
def problem_spec (f : Nat → List Nat) (n : Nat) : Prop :=
  (∀ i (h : i < (f n).length), (f n).get ⟨i, h⟩ = i) ∧ f (n + 1) = []
"#;
    // A valid global contract is not callable at the concrete input. The point
    // adapter must reject that target construction and preserve UNKNOWN, rather
    // than silently changing ∀ n into a pointwise specification.
    let global = r#"
def fib_spec : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib_spec (n + 1) + fib_spec n
def problem_spec (implementation : Nat → Nat) : Prop :=
  ∀ n : Nat, implementation n = fib_spec n
"#;
    let successor_guard = r#"
def problem_spec (f : Nat → List Nat) (n : Nat) : Prop :=
  ∀ i : Nat, i + 1 < n → (f n)[i]! = i
"#;
    let divisor_guard = r#"
def problem_spec (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ x : Nat, x ∣ n → x < n → x ≤ f n
"#;
    let higher_guard = r#"
def problem_spec (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ i : Nat, i + 1 < n → f i = 0
"#;
    let rat = reference(project, 2)?;
    let binary = reference(project, 79)?;
    let prefix = reference(project, 14)?;
    let encode = reference(project, 93)?;
    let divisor = reference(project, 24)?;
    let fib = reference(project, 55)?;
    let triangle = reference(project, 157)?;
    let paren_groups = reference(project, 1)?;
    let below_zero = reference(project, 3)?;
    let intersperse = reference(project, 5)?;
    let depth = reference(project, 6)?;
    // Exact v35 Problem10 source-bound production points. The three positive
    // and one negative point are deliberately separate cases; this is not a
    // reference-backed correctness claim.
    let v35_palindrome = r#"
 def problem_spec
 -- function signature
 (implementation: String → String)
 -- inputs
 (string: String) :=
 -- spec
 let spec (result: String) :=
 is_palindrome result ∧
 result.length ≥ string.length ∧
 string.isPrefixOf result ∧
 -- comprehensive check that the result is the shortest palindrome
 (∀ (possible_palindrome: String),
 string.isPrefixOf possible_palindrome →
 is_palindrome possible_palindrome →
 result.length ≤ possible_palindrome.length);
 -- program termination
 ∃ result, implementation string = result ∧
 -- return value satisfies spec
 spec result
"#;
    let split_pair = r#"
def hasAtLeastTwo (xs : List Rat) : Prop :=
  ∃ x y rest, xs = x :: y :: rest

def closePair (xs : List Rat) (threshold : Rat) : Prop :=
  ∃ pre mid post : List Rat, ∃ x y : Rat,
    xs = pre ++ [x] ++ mid ++ [y] ++ post ∧ abs (x - y) < threshold

def problem_spec (implementation : List Rat → Rat → Bool) (numbers : List Rat) (threshold : Rat) : Prop :=
  hasAtLeastTwo numbers →
    (implementation numbers threshold = true ↔ closePair numbers threshold)
"#;
    let split_substring = r#"
def containsSubstring (text needle : String) : Prop :=
  ∃ before after : List Char, text.toList = before ++ needle.toList ++ after

def stableFilterSpec (strings : List String) (substring : String) (result : List String) : Prop :=
  match strings with
  | [] => result = []
  | x :: xs =>
      (containsSubstring x substring ∧
        ∃ tail : List String, result = x :: tail ∧ stableFilterSpec xs substring tail) ∨
      (¬ containsSubstring x substring ∧ stableFilterSpec xs substring result)

def problem_spec
    (implementation : List String → String → List String)
    (strings : List String)
    (substring : String) : Prop :=
  stableFilterSpec strings substring (implementation strings substring)
"#;
    let gcd_reference = reference(project, 13)?;
    let match_parens = reference(project, 119)?;
    let mini_roman = reference(project, 156)?;
    let cases = [
        (
            "v35_positive_a",
            v35_palindrome,
            vec![json!("a")],
            json!("a"),
            Some(true),
        ),
        (
            "v35_positive_aa",
            v35_palindrome,
            vec![json!("aa")],
            json!("aa"),
            Some(true),
        ),
        (
            "v35_positive_aba",
            v35_palindrome,
            vec![json!("aba")],
            json!("aba"),
            Some(true),
        ),
        (
            "v35_negative_a_b",
            v35_palindrome,
            vec![json!("a")],
            json!("b"),
            Some(false),
        ),
        (
            "private_reference_119_outside_guard",
            match_parens.as_str(),
            vec![json!(["x", ")"])],
            json!("arbitrary"),
            Some(true),
        ),
        (
            "private_reference_119_positive",
            match_parens.as_str(),
            vec![json!([")", "("])],
            json!("Yes"),
            Some(true),
        ),
        (
            "private_reference_119_negative",
            match_parens.as_str(),
            vec![json!([")", "("])],
            json!("No"),
            Some(false),
        ),
        (
            "private_reference_156_outside_guard",
            mini_roman.as_str(),
            vec![json!(1001)],
            json!("arbitrary"),
            Some(true),
        ),
        (
            "private_reference_156_positive",
            mini_roman.as_str(),
            vec![json!(4)],
            json!("iv"),
            Some(true),
        ),
        (
            "private_reference_156_negative",
            mini_roman.as_str(),
            vec![json!(4)],
            json!("iiii"),
            Some(false),
        ),
        (
            "v32_pair_positive",
            split_pair,
            vec![json!([0, 1]), json!(2)],
            json!(true),
            Some(true),
        ),
        (
            "v32_pair_negative",
            split_pair,
            vec![json!([0, 1]), json!(2)],
            json!(false),
            Some(false),
        ),
        (
            "v32_infix_positive",
            split_substring,
            vec![json!(["hello", "world"]), json!("ell")],
            json!(["hello"]),
            Some(true),
        ),
        (
            "v32_infix_negative",
            split_substring,
            vec![json!(["hello", "world"]), json!("ell")],
            json!(["world"]),
            Some(false),
        ),
        (
            "v32_gcd_positive",
            gcd_reference.as_str(),
            vec![json!(6), json!(9)],
            json!(3),
            Some(true),
        ),
        (
            "v32_gcd_negative",
            gcd_reference.as_str(),
            vec![json!(6), json!(9)],
            json!(1),
            Some(false),
        ),
        (
            "nat_positive_simp_closes",
            nat,
            vec![json!(2)],
            json!(3),
            Some(true),
        ),
        ("nat_negative", nat, vec![json!(2)], json!(4), Some(false)),
        (
            "nat_precondition_false_vacuous",
            nat,
            vec![json!(0)],
            json!(99),
            Some(true),
        ),
        (
            "string_positive",
            string,
            vec![json!("ab")],
            json!("ba"),
            Some(true),
        ),
        (
            "string_negative",
            string,
            vec![json!("ab")],
            json!("ab"),
            Some(false),
        ),
        (
            "list_positive",
            list,
            vec![json!([1, 2])],
            json!([2, 1]),
            Some(true),
        ),
        (
            "list_negative",
            list,
            vec![json!([1, 2])],
            json!([]),
            Some(false),
        ),
        (
            "reference_rat_positive",
            rat.as_str(),
            vec![json!(3.75)],
            json!(0.75),
            Some(true),
        ),
        (
            "reference_rat_negative",
            rat.as_str(),
            vec![json!(2.5)],
            json!(2),
            Some(false),
        ),
        (
            "reference_binary_positive",
            binary.as_str(),
            vec![json!(1)],
            json!("db1db"),
            Some(true),
        ),
        (
            "reference_binary_negative",
            binary.as_str(),
            vec![json!(1)],
            json!("db0db"),
            Some(false),
        ),
        (
            "higher_order_both_polarities_unknown",
            higher_order,
            vec![json!(0)],
            json!(0),
            None,
        ),
        (
            "dependent_index_positive",
            dependent,
            vec![json!(3)],
            json!([0, 1, 2]),
            Some(true),
        ),
        (
            "dependent_index_negative",
            dependent,
            vec![json!(3)],
            json!([0, 1, 3]),
            Some(false),
        ),
        (
            "dependent_index_empty",
            dependent,
            vec![json!(0)],
            json!([]),
            Some(true),
        ),
        (
            "higher_order_dependent_still_unknown",
            higher_dependent,
            vec![json!(2)],
            json!([0, 1]),
            None,
        ),
        (
            "global_contract_target_mismatch_unknown",
            global,
            vec![json!(1)],
            json!(1),
            None,
        ),
        (
            "successor_guard_zero",
            successor_guard,
            vec![json!(0)],
            json!([]),
            Some(true),
        ),
        (
            "successor_guard_one",
            successor_guard,
            vec![json!(1)],
            json!([]),
            Some(true),
        ),
        (
            "successor_guard_positive",
            successor_guard,
            vec![json!(3)],
            json!([0, 1]),
            Some(true),
        ),
        (
            "successor_guard_negative",
            successor_guard,
            vec![json!(3)],
            json!([0, 7]),
            Some(false),
        ),
        (
            "divisor_guard_zero",
            divisor_guard,
            vec![json!(0)],
            json!(0),
            Some(true),
        ),
        (
            "divisor_guard_one",
            divisor_guard,
            vec![json!(1)],
            json!(0),
            Some(true),
        ),
        (
            "divisor_guard_square",
            divisor_guard,
            vec![json!(49)],
            json!(7),
            Some(true),
        ),
        (
            "higher_order_guarded_still_unknown",
            higher_guard,
            vec![json!(3)],
            json!(0),
            None,
        ),
        // Actual v4-fixed preparation points (including wrong proposed labels).
        // Labels containing positive/negative name the proposed label, not a
        // claim of proof success. None preserves genuinely unresolved targets.
        (
            "v4_matrix14_prefix_positive",
            prefix.as_str(),
            vec![json!("cat")],
            json!(["c", "ca", "cat"]),
            Some(true),
        ),
        (
            "v4_matrix14_prefix_negative",
            prefix.as_str(),
            vec![json!("cat")],
            json!(["cat", "ca", "c"]),
            Some(false),
        ),
        (
            "v4_matrix93_encode_positive",
            encode.as_str(),
            vec![json!("bD")],
            json!("Bd"),
            Some(true),
        ),
        (
            "v4_matrix93_encode_negative",
            encode.as_str(),
            vec![json!("bD")],
            json!("bd"),
            Some(false),
        ),
        (
            "reference_encode_vowels_positive",
            encode.as_str(),
            vec![json!("aE")],
            json!("Cg"),
            Some(true),
        ),
        (
            "reference_encode_vowels_negative",
            encode.as_str(),
            vec![json!("aE")],
            json!("cg"),
            Some(false),
        ),
        (
            "reference_encode_empty",
            encode.as_str(),
            vec![json!("")],
            json!(""),
            Some(true),
        ),
        (
            "reference_encode_false_precondition",
            encode.as_str(),
            vec![json!("1")],
            json!(""),
            Some(true),
        ),
        (
            "v4_matrix24_divisor_positive",
            divisor.as_str(),
            vec![json!(12)],
            json!(6),
            Some(true),
        ),
        (
            "v4_matrix24_divisor_negative",
            divisor.as_str(),
            vec![json!(12)],
            json!(5),
            Some(false),
        ),
        (
            "v4_matrix55_inductive_base0",
            fib.as_str(),
            vec![json!(0)],
            json!(0),
            Some(true),
        ),
        (
            "v4_matrix55_claimed_negative_is_positive",
            fib.as_str(),
            vec![json!(1)],
            json!(1),
            Some(true),
        ),
        (
            "v4_matrix79_claimed_positive_is_negative",
            binary.as_str(),
            vec![json!(5)],
            json!("101"),
            Some(false),
        ),
        (
            "v4_matrix157_claimed_negative_is_positive",
            triangle.as_str(),
            vec![json!(2), json!(3), json!(4)],
            json!(false),
            Some(true),
        ),
        (
            "v4_bridge1_groups_positive",
            paren_groups.as_str(),
            vec![json!(" (()) () ")],
            json!(["(())", "()"]),
            Some(true),
        ),
        (
            "v4_bridge1_groups_negative",
            paren_groups.as_str(),
            vec![json!("(())()")],
            json!(["()", "(())"]),
            Some(false),
        ),
        (
            "v4_bridge3_positive",
            below_zero.as_str(),
            vec![json!([-1])],
            json!(true),
            Some(true),
        ),
        (
            "v4_bridge3_claimed_negative_is_positive",
            below_zero.as_str(),
            vec![json!([1, -1])],
            json!(false),
            Some(true),
        ),
        (
            "v4_bridge5_intersperse_positive",
            intersperse.as_str(),
            vec![json!([1, 2, 3]), json!(0)],
            json!([1, 0, 2, 0, 3]),
            Some(true),
        ),
        (
            "v4_bridge5_intersperse_negative",
            intersperse.as_str(),
            vec![json!([1, 2, 3]), json!(0)],
            json!([1, 0, 2, 3]),
            Some(false),
        ),
        (
            "v4_bridge6_depth_positive",
            depth.as_str(),
            vec![json!("(()) ()")],
            json!([2, 1]),
            Some(true),
        ),
        (
            "v4_bridge6_depth_negative",
            depth.as_str(),
            vec![json!("(()) ()")],
            json!([2, 2]),
            Some(false),
        ),
    ];
    let mut results = Vec::new();
    let mut mismatches = Vec::new();
    for (label, source, arguments, output, expected) in cases {
        // Optional focused debugging still exercises the production generator.
        // Leave unset for the complete acceptance regression.
        if std::env::var("NLSPEC_POINT_PROOF_CASE_FILTER")
            .is_ok_and(|filter| !label.contains(&filter))
        {
            continue;
        }
        Runtime::safe_source(source)?;
        let point = Point { arguments, output };
        let first_id = counter.load(Ordering::SeqCst);
        // Same deterministic phase used by Runtime before ANY model fallback;
        // includes the production proposition, tactics, subprocess and axiom audit.
        let checked = if label.starts_with("v35_") {
            checker
                .point_truth_mode(
                    &[
                        "import CleverImports".into(),
                        "import CleverDataset.ImprovedMickey.Problem10".into(),
                    ],
                    source,
                    &point,
                    expected,
                )
                .await?
        } else {
            checker
                .point_truth(&["import CleverImports".into()], source, &point)
                .await?
        };
        let mut trace = Vec::new();
        for id in first_id..counter.load(Ordering::SeqCst) {
            let receipt = work.join(format!("check-{}-{id}.result.json", std::process::id()));
            if !receipt.exists() {
                continue;
            }
            let row: Value = serde_json::from_slice(&std::fs::read(&receipt)?)?;
            let timing_path = work.join(format!("check-{}-{id}.timing.json", std::process::id()));
            let timing: Value = serde_json::from_slice(&std::fs::read(timing_path)?)?;
            ensure!(
                timing["backend"] == "persistent-lean-repl",
                "{label}: production proof did not use REPL"
            );
            for field in [
                "startup_wait_seconds",
                "queue_seconds",
                "worker_startup_seconds",
                "process_seconds",
            ] {
                ensure!(
                    timing[field].as_f64().is_some_and(|seconds| seconds >= 0.0),
                    "{label}: missing separated timing {field}"
                );
            }
            let diagnostic = row["diagnostic"].as_str().unwrap_or_default();
            ensure!(
                !diagnostic.contains("No goals to be solved"),
                "{label}: zero-goal regression"
            );
            ensure!(
                !diagnostic.contains("simp_all made no progress"),
                "{label}: simp regression"
            );
            // The theorem must still quantify over arbitrary completions, not a
            // constant implementation even for genuinely higher-order contracts.
            let generated = std::fs::read_to_string(
                work.join(format!("check-{}-{id}.lean", std::process::id())),
            )?;
            if label == "global_contract_target_mismatch_unknown" {
                ensure!(
                    diagnostic.contains("Function expected at") && diagnostic.contains("Prop"),
                    "global arity mismatch must remain explicit"
                );
                ensure!(
                    generated.contains("∀ n : Nat, implementation n = fib_spec n"),
                    "global semantics changed"
                );
            }
            let target = generated
                .split_once("\ntheorem ")
                .context("generated theorem missing")?
                .1;
            let target_positive = if label.starts_with("v35_") {
                point.dummy_proposition(true)?
            } else {
                point.proposition()?
            };
            let target_negative = if label.starts_with("v35_") {
                point.dummy_proposition(false)?
            } else {
                point.proposition_with_polarity(false)?
            };
            ensure!(
                target.contains(&target_positive) || target.contains(&target_negative),
                "{label}: point target changed"
            );
            trace.push(json!({"receipt":receipt,"ok":row["ok"]}));
        }
        if label.starts_with("v35_") {
            ensure!(
                trace.len() == 1,
                "{label}: expected one isolated polarity attempt"
            );
        } else if expected == Some(false) {
            ensure!(
                trace.len() == 2 && trace[0]["ok"] == false && trace[1]["ok"] == true,
                "{label}: deterministic negative must follow failed positive"
            );
        }
        let returned_audit = match &checked {
            DeterministicPoint::Proven(_, _, receipt) => receipt.clone(),
            DeterministicPoint::Unresolved(audit) => audit.artifact.clone(),
        };
        let (actual, receipts) = match checked {
            DeterministicPoint::Proven(polarity, check, audit_receipt) => {
                ensure!(
                    audit_receipt
                        == work.join(format!(
                            "point-{}-{first_id}.result.json",
                            std::process::id()
                        )),
                    "{label}: exact structured audit receipt"
                );
                ensure!(
                    check.ok && !check.diagnostic.contains("sorryAx"),
                    "{label}: unaudited proof"
                );
                (Some(polarity), vec![check.artifact])
            }
            DeterministicPoint::Unresolved(audit) => {
                if label.starts_with("v35_") {
                    ensure!(
                        audit.attempts.len() == 1,
                        "{label}: isolated polarity required"
                    );
                } else {
                    ensure!(
                        audit.attempts.len() == 2
                            && audit.attempts[0].positive
                            && !audit.attempts[1].positive,
                        "{label}: both polarities required"
                    );
                }
                let mut receipts = Vec::new();
                for PointAttempt { checked: check, .. } in audit.attempts {
                    ensure!(
                        !check.ok && check.definitive_rejection,
                        "{label}: expected Lean search failure, not timeout/cancellation"
                    );
                    receipts.push(check.artifact);
                }
                (None, receipts)
            }
        };
        let journal_path = returned_audit;
        let journal: Value = serde_json::from_slice(&std::fs::read(&journal_path)?)?;
        ensure!(
            journal["schema"] == "rust-native-point-proof/v1"
                && journal["point"] == serde_json::to_value(&point)?
                && journal["artifact"] == serde_json::to_value(&journal_path)?,
            "{label}: journal binding"
        );
        ensure!(
            journal["truth"] == serde_json::to_value(actual)?
                && journal["status"]
                    == if actual.is_some() {
                        "proven"
                    } else {
                        "unresolved"
                    },
            "{label}: journal outcome"
        );
        if label.starts_with("v35_") {
            ensure!(journal["source"] == source, "{label}: exact source binding");
            let support = vec![
                "import CleverImports".to_owned(),
                "import CleverDataset.ImprovedMickey.Problem10".to_owned(),
            ];
            ensure!(
                journal["support"] == serde_json::to_value(&support)?,
                "{label}: exact support binding"
            );
            ensure!(
                journal["dummy"] == true,
                "{label}: v35 must use dummy proposition mode"
            );
            ensure!(
                journal["reused_from_audit"].is_null(),
                "{label}: v34 audit must not be reused for v35"
            );
            ensure!(
                journal["point"] == serde_json::to_value(&point)?,
                "{label}: exact point I/O binding"
            );
            let attempts = journal["attempts"].as_array().context("v35 attempts")?;
            ensure!(attempts.len() == 1, "{label}: exactly one isolated attempt");
            let attempt = &attempts[0];
            ensure!(
                attempt["positive"] == serde_json::to_value(expected.unwrap())?,
                "{label}: exact polarity binding"
            );
            ensure!(
                attempt["proposition"] == point.dummy_proposition(expected.unwrap())?,
                "{label}: exact dummy proposition binding"
            );
            let theorem = attempt["name"].as_str().context("v35 theorem name")?;
            ensure!(
                theorem.starts_with("nlspec_checked_"),
                "{label}: theorem name binding"
            );
            let check_artifact = attempt["checked"]["artifact"]
                .as_str()
                .context("v35 check artifact")?;
            ensure!(
                Path::new(check_artifact).is_file(),
                "{label}: check artifact binding"
            );
            let check_source = Path::new(check_artifact)
                .file_name()
                .and_then(|name| name.to_str())
                .and_then(|name| name.strip_suffix(".result.json"))
                .map(|name| Path::new(check_artifact).with_file_name(format!("{name}.lean")))
                .context("check artifact must use the .result.json receipt naming")?;
            ensure!(
                check_source.is_file(),
                "{label}: theorem source artifact binding"
            );
            let theorem_source = std::fs::read_to_string(check_source)?;
            ensure!(
                theorem_source.contains(&format!("theorem {theorem} :")),
                "{label}: theorem/source binding"
            );
            ensure!(
                Path::new(journal["artifact"].as_str().context("journal artifact")?).is_file(),
                "{label}: attempt journal artifact"
            );
        }

        let attempts = journal["attempts"].as_array().context("journal attempts")?;
        ensure!(
            attempts.len() == trace.len(),
            "{label}: lost attempt diagnostics"
        );
        for attempt in attempts {
            ensure!(
                attempt["phase"] == "deterministic"
                    && attempt["checked"]["diagnostic"]
                        .as_str()
                        .is_some_and(|s| !s.is_empty()),
                "{label}: missing production diagnostics"
            );
        }
        results.push(json!({"label":label,"point":point,"expected":expected,"actual":actual,"receipts":receipts,"journal":journal_path,"deterministic_trace":trace}));
        atomic_json(&work.join("summary.json"), &results)?;
        eprintln!("{label}: {actual:?}");
        if actual != expected {
            mismatches.push(format!("{label}: expected {expected:?}, got {actual:?}"));
        }
    }
    if let Some(Ok(pool)) = lean_repl.get() {
        pool.close().await?;
    }
    ensure!(
        lean.snapshot().active == 0,
        "production point checker leaked leases"
    );
    eprintln!("verification artifacts: {}", work.display());
    ensure!(
        !results.is_empty(),
        "case filter selected no regression cases"
    );
    ensure!(
        mismatches.is_empty(),
        "{}; see {}",
        mismatches.join("; "),
        work.display()
    );
    Ok(())
}

#[tokio::test]
#[ignore = "requires explicit saved Lean corpus via NLSPEC_LEAN_BENCH_CORPUS; zero APIs"]
async fn lean_repl_saved_corpus_benchmark() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    let corpus = PathBuf::from(
        std::env::var_os("NLSPEC_LEAN_BENCH_CORPUS").context("saved Lean corpus path")?,
    );
    let files: Vec<_> = std::fs::read_dir(&corpus)
        .with_context(|| format!("read saved corpus {}", corpus.display()))?
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("check-") && name.ends_with(".lean"))
        })
        .collect();
    let mut cases = Vec::new();
    for path in files {
        let source = tokio::fs::read_to_string(&path).await?;
        let Some(body) = source.strip_prefix("import CleverImports\n") else {
            continue;
        };
        if !body
            .lines()
            .last()
            .is_some_and(|line| line.trim_start().starts_with("#print axioms "))
        {
            continue;
        }
        let Some(target) = body
            .lines()
            .last()
            .and_then(|line| line.trim().strip_prefix("#print axioms "))
        else {
            continue;
        };
        let result_path = path.with_extension("result.json");
        let successful = result_path.exists()
            && tokio::fs::read(&result_path)
                .await
                .ok()
                .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
                .and_then(|result| result.get("ok").and_then(Value::as_bool))
                .unwrap_or(false);
        if !successful {
            continue;
        }
        cases.push((body.to_owned(), target.to_owned()));
    }
    ensure!(
        cases.len() >= 16,
        "need 16 successful saved proof checks, found {}",
        cases.len()
    );
    cases.truncate(16);
    let work = project.join(format!(
        "tmp/lean-saved-corpus-benchmark-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    let support_dir = work.join("support");
    tokio::fs::create_dir_all(&support_dir)
        .await
        .with_context(|| {
            format!(
                "create corpus benchmark support dir {}",
                support_dir.display()
            )
        })?;
    let gate = MachineGate::lean(Some(16)).await?;
    let compile = ProcessSpec::new(
        "lake",
        ProcessLimits::new(Duration::from_secs(60), Duration::from_secs(2), 262144)
            .map_err(anyhow::Error::msg)?,
    )
    .map_err(anyhow::Error::msg)?
    .arg("-d")
    .arg(project)
    .arg("env")
    .arg("lean")
    .arg("-R")
    .arg(project.join("clever-improving"))
    .arg("-o")
    .arg(support_dir.join("CleverImports.olean"))
    .arg(project.join("clever-improving/CleverImports.lean"))
    .own_process_group();
    ensure!(
        matches!(spawn_admitted(compile,gate.acquire().await?).wait().await,ProcessOutcome::Exited{status,..} if status.success()),
        "CleverImports build failed"
    );
    let counter = AtomicU64::new(0);
    let cache = std::sync::Mutex::new(HashMap::new());
    let point_cache = PointCache::default();
    let repl = tokio::sync::OnceCell::new();
    let checker = LeanChecker {
        project,
        work: &work,
        lean_path: &support_dir,
        one_shot_checks: false,
        counter: &counter,
        lean: &gate,
        circuit: None,
        check_cache: &cache,
        point_cache: &point_cache,
        lean_repl: &repl,
    };
    let support = vec!["import CleverImports".to_owned()];
    let baseline = std::time::Instant::now();
    for (body, _) in &cases {
        let checked = checker.run_process_check(&support, "", body, true).await?;
        ensure!(checked.ok, "one-shot corpus replay failed");
    }
    let baseline_seconds = baseline.elapsed().as_secs_f64();
    let pool_start = std::time::Instant::now();
    let pool = Arc::new(
        LeanReplPool::start(
            project,
            &work.join("pool"),
            std::env::join_paths(std::iter::once(support_dir.clone()).chain(
                std::env::split_paths(&std::env::var_os("LEAN_PATH").unwrap_or_default()),
            ))?,
            &gate,
            LeanReplLimits {
                idle_timeout: Duration::from_secs(9 * 60 * 60),
                ..Default::default()
            },
        )
        .await?,
    );
    let startup_seconds = pool_start.elapsed().as_secs_f64();
    let requests = std::time::Instant::now();
    let mut tasks = tokio::task::JoinSet::new();
    for (body, target) in &cases {
        let pool = pool.clone();
        let body = body.clone();
        let target = target.clone();
        tasks.spawn(async move { pool.check(&body, "saved-check.lean", &target).await });
    }
    while let Some(result) = tasks.join_next().await {
        let response = result??;
        ensure!(
            response.ok,
            "REPL corpus replay failed: {}",
            response.output
        );
    }
    let pool_seconds = requests.elapsed().as_secs_f64();
    pool.close().await?;
    ensure!(
        gate.snapshot().active == 0,
        "REPL corpus benchmark leaked leases"
    );
    let report = json!({"cases":cases.len(),"one_shot_serial_seconds":baseline_seconds,"pool_startup_seconds":startup_seconds,"pool_concurrent_seconds":pool_seconds,"pool_total_seconds":startup_seconds+pool_seconds,"request_only_speedup":baseline_seconds/pool_seconds,"successful_saved_proof_subset":true,"scope":"v24 saved Lean sources, no API, selected only prior successful checks; not unbiased end-to-end estimator"});
    atomic_json(&work.join("benchmark.json"), &report)?;
    println!("saved Lean corpus benchmark {} {}", work.display(), report);
    Ok(())
}

#[tokio::test]
#[ignore = "requires local Lean/Mathlib; compares 16 serial process checks to 16 pooled checks; zero API"]
async fn lean_repl_pool_throughput_benchmark() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    let work = project.join(format!(
        "tmp/lean-repl-pool-benchmark-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    let support_dir = work.join("support");
    tokio::fs::create_dir_all(&support_dir).await?;
    let gate = MachineGate::lean(Some(16)).await?;
    let compile = ProcessSpec::new(
        "lake",
        ProcessLimits::new(Duration::from_secs(60), Duration::from_secs(2), 262144)
            .map_err(anyhow::Error::msg)?,
    )
    .map_err(anyhow::Error::msg)?
    .arg("-d")
    .arg(project)
    .arg("env")
    .arg("lean")
    .arg("-R")
    .arg(project.join("clever-improving"))
    .arg("-o")
    .arg(support_dir.join("CleverImports.olean"))
    .arg(project.join("clever-improving/CleverImports.lean"))
    .own_process_group();
    ensure!(
        matches!(spawn_admitted(compile, gate.acquire().await?).wait().await, ProcessOutcome::Exited { status, .. } if status.success()),
        "CleverImports build failed"
    );
    let counter = AtomicU64::new(0);
    let check_cache = std::sync::Mutex::new(HashMap::new());
    let point_cache = PointCache::default();
    let lean_repl = tokio::sync::OnceCell::new();
    let checker = LeanChecker {
        project,
        work: &work,
        lean_path: &support_dir,
        one_shot_checks: false,
        counter: &counter,
        lean: &gate,
        circuit: None,
        check_cache: &check_cache,
        point_cache: &point_cache,
        lean_repl: &lean_repl,
    };
    let support = vec!["import CleverImports".to_owned()];
    let source = "def bench_id (n : Nat) : Nat := n";
    let baseline_start = std::time::Instant::now();
    for index in 0..16 {
        let name = format!("nlspec_serial_{index}");
        let suffix =
            format!("theorem {name} : bench_id {index} = {index} := by rfl\n#print axioms {name}");
        let checked = checker
            .run_process_check(&support, source, &suffix, true)
            .await?;
        ensure!(
            checked.ok,
            "serial Lean check {index} failed: {}",
            checked.diagnostic
        );
    }
    let baseline_seconds = baseline_start.elapsed().as_secs_f64();
    let pool_start = std::time::Instant::now();
    let pool = Arc::new(
        LeanReplPool::start(
            project,
            &work.join("pool"),
            std::env::join_paths(std::iter::once(support_dir.clone()).chain(
                std::env::split_paths(&std::env::var_os("LEAN_PATH").unwrap_or_default()),
            ))?,
            &gate,
            LeanReplLimits {
                idle_timeout: Duration::from_secs(9 * 60 * 60),
                ..Default::default()
            },
        )
        .await?,
    );
    let pool_startup_seconds = pool_start.elapsed().as_secs_f64();
    let requests_start = std::time::Instant::now();
    let mut checks = tokio::task::JoinSet::new();
    for index in 0..16 {
        let pool = pool.clone();
        let body =
            format!("{source}\ntheorem nlspec_pool_{index} : bench_id {index} = {index} := by rfl");
        checks.spawn(async move {
            pool.check(
                &body,
                "pool-benchmark.lean",
                &format!("nlspec_pool_{index}"),
            )
            .await
        });
    }
    while let Some(result) = checks.join_next().await {
        let response = result??;
        ensure!(response.ok, "pooled Lean check failed: {}", response.output);
    }
    let pool_request_seconds = requests_start.elapsed().as_secs_f64();
    pool.close().await?;
    ensure!(gate.snapshot().active == 0, "REPL pool leaked Lean leases");
    let report = json!({"serial_16_seconds":baseline_seconds,"pool_startup_seconds":pool_startup_seconds,"pool_16_concurrent_seconds":pool_request_seconds,"pool_total_seconds":pool_startup_seconds+pool_request_seconds,"speedup_requests_only":baseline_seconds/pool_request_seconds,"scope":"local exact Lean checks, zero API, not end-to-end experiment"});
    atomic_json(&work.join("benchmark.json"), &report)?;
    println!("Lean pool benchmark {} {}", work.display(), report);
    Ok(())
}

#[tokio::test]
#[ignore = "requires local Lean 4.24, zero API"]
async fn point_compile_gate_real_lean() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let work = std::env::temp_dir().join(format!("point-compile-gate-{}", std::process::id()));
    tokio::fs::create_dir(&work).await?;
    let checker = LeanChecker {
        project: &project,
        work: &work,
        lean_path: &work,
        one_shot_checks: true,
        counter: &AtomicU64::new(0),
        lean: &MachineGate::lean(Some(1)).await?,
        circuit: None,
        check_cache: &CheckCache::default(),
        point_cache: &PointCache::default(),
        lean_repl: &tokio::sync::OnceCell::new(),
    };
    let point = Point {
        arguments: vec![json!(0)],
        output: json!(0),
    };
    let valid = "def problem_spec (_ : Nat → Nat) (_ : Nat) : Prop := False";
    for (support, source, expected_diagnostic) in [
        (vec![], "def problem_spec := Missing.api", "Missing.api"),
        (vec![], "def problem_spec := )", "unexpected token"),
        (
            vec![],
            "def problem_spec (_ : Nat → Nat) (_ : Nat) : Prop := (true : Bool) = (0 : Nat)",
            "type mismatch",
        ),
        (
            vec![],
            "def problem_spec (_ : Nat → String) (_ : Nat) : Prop := True",
            "OfNat String 0",
        ),
        (
            vec![
                "import Imports.AllImports".into(),
                "import CleverImports".into(),
            ],
            valid,
            "original and improved CLEVER support cannot share",
        ),
    ] {
        let id = checker.counter.load(Ordering::SeqCst);
        let Err(error) = checker
            .point_truth_mode(&support, source, &point, Some(true))
            .await
        else {
            anyhow::bail!("expected compile error for {source}");
        };
        assert!(error.is::<crate::method::workflow::ProofCompileError>());
        assert!(
            format!("{error:#}")
                .to_lowercase()
                .contains(&expected_diagnostic.to_lowercase()),
            "{error:#}"
        );
        let audit: Value = serde_json::from_slice(&std::fs::read(
            work.join(format!("point-{}-{id}.result.json", std::process::id())),
        )?)?;
        assert_eq!(audit["status"], "proof_compile_error");
        assert!(audit["truth"].is_null());
    }
    let DeterministicPoint::Unresolved(audit) = checker
        .point_truth_mode(&[], valid, &point, Some(true))
        .await?
    else {
        anyhow::bail!("failed positive proof should remain unresolved");
    };
    assert_eq!(audit.status, "unresolved");
    assert!(audit.truth.is_none());
    assert!(audit.attempts[0].checked.definitive_rejection);
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[tokio::test]
#[ignore = "requires local Lean/Mathlib; exact-cache benchmark, zero API"]
async fn exact_check_cache_real_lean() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    let work = project.join(format!(
        "tmp/lean-exact-cache-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    tokio::fs::create_dir_all(&work).await?;
    let counter = AtomicU64::new(0);
    let check_cache = std::sync::Mutex::new(HashMap::new());
    let point_cache = PointCache::default();
    let lean_repl = tokio::sync::OnceCell::new();
    let lean = MachineGate::lean(Some(1)).await?;
    let checker = LeanChecker {
        project,
        work: &work,
        lean_path: &work,
        one_shot_checks: false,
        counter: &counter,
        lean: &lean,
        circuit: None,
        check_cache: &check_cache,
        point_cache: &point_cache,
        lean_repl: &lean_repl,
    };
    let support = vec!["import Mathlib".to_owned()];
    let source = "theorem cache_checked : (1 : Nat) + 1 = 2 := by decide";
    let suffix = "#print axioms cache_checked";
    let cold_start = std::time::Instant::now();
    let (a, b) = tokio::join!(
        checker.check(&support, source, suffix, true),
        checker.check(&support, source, suffix, true)
    );
    let cold_seconds = cold_start.elapsed().as_secs_f64();
    let (a, b) = (a?, b?);
    ensure!(
        a.ok && b.ok && a.artifact == b.artifact,
        "identical concurrent checks must share audited result"
    );
    ensure!(
        counter.load(Ordering::SeqCst) == 1,
        "one physical Lean check for duplicate futures"
    );
    let warm_start = std::time::Instant::now();
    for _ in 0..20 {
        let hit = checker.check(&support, source, suffix, true).await?;
        ensure!(
            hit.ok && hit.artifact == a.artifact,
            "warm check preserves original receipt"
        );
    }
    let warm_seconds = warm_start.elapsed().as_secs_f64();
    ensure!(
        counter.load(Ordering::SeqCst) == 1,
        "warm checks must not launch Lean"
    );
    for _ in 0..2 {
        let rejected = checker
            .check(&support, "def bad : Nat := true", "", false)
            .await?;
        ensure!(!rejected.ok, "invalid Lean must stay rejected");
    }
    ensure!(
        counter.load(Ordering::SeqCst) == 3,
        "failed checks must be retried rather than cached"
    );
    // A clean earlier report must never mask an unaudited immutable target.
    let poisoned = "theorem clean : True := by trivial\n#print axioms clean\naxiom untrusted : False\ntheorem poisoned : False := untrusted";
    for _ in 0..2 {
        let rejected = checker
            .check(&support, poisoned, "#print axioms poisoned", true)
            .await?;
        ensure!(
            !rejected.ok && rejected.diagnostic.contains("untrusted"),
            "wrong-target axiom report accepted"
        );
        ensure!(
            Path::new(&rejected.artifact).exists(),
            "missing rejected check receipt"
        );
    }
    ensure!(
        check_cache.lock().unwrap().len() == 1,
        "rejected target cached"
    );

    // Cancellation during gate admission must remove the uninitialized exact
    // entry. A later identical check runs and retains its own durable receipt.
    let held = lean.acquire().await?;
    let cancelled_source = "def cancelled_check : Nat := 1";
    ensure!(
        tokio::time::timeout(
            Duration::from_millis(30),
            checker.check(&support, cancelled_source, "", false)
        )
        .await
        .is_err(),
        "check should wait on held admission"
    );
    ensure!(
        check_cache.lock().unwrap().len() == 1,
        "cancelled exact entry retained"
    );
    let cancelled_point = Point {
        arguments: vec![json!(2)],
        output: json!(3),
    };
    ensure!(
        tokio::time::timeout(
            Duration::from_millis(30),
            checker.point_truth(
                &support,
                "def problem_spec (f : Nat → Nat) (n : Nat) : Prop := f n = n + 1",
                &cancelled_point
            )
        )
        .await
        .is_err(),
        "point should wait on held admission"
    );
    ensure!(
        check_cache.lock().unwrap().len() == 1 && point_cache.entries.lock().unwrap().is_empty(),
        "cancelled point retained cache entries"
    );
    drop(held);
    let retried = checker.check(&support, cancelled_source, "", false).await?;
    ensure!(
        retried.ok && Path::new(&retried.artifact).exists(),
        "cancelled check not retryable"
    );

    // A filesystem error is not a cache result either.
    let error_work = work.join("missing");
    let error_checker = LeanChecker {
        work: &error_work,
        ..checker
    };
    let error_source = "def retry_after_error : Nat := 1";
    let before_error = check_cache.lock().unwrap().len();
    for _ in 0..2 {
        ensure!(
            error_checker
                .check(&support, error_source, "", false)
                .await
                .is_err(),
            "missing directory should fail"
        );
        ensure!(
            check_cache.lock().unwrap().len() == before_error,
            "error cached"
        );
    }
    tokio::fs::create_dir(&error_work).await?;
    ensure!(
        error_checker
            .check(&support, error_source, "", false)
            .await?
            .ok,
        "check did not recover from error"
    );

    let point_source = "def problem_spec (f : Nat → Nat) (n : Nat) : Prop := f n = n + 1";
    for (output, truth) in [(3, true), (4, false)] {
        let point = Point {
            arguments: vec![json!(2)],
            output: json!(output),
        };
        let DeterministicPoint::Proven(actual, original, original_audit) =
            checker.point_truth(&support, point_source, &point).await?
        else {
            anyhow::bail!("point was unresolved")
        };
        ensure!(actual == truth, "wrong point polarity");
        let physical = counter.load(Ordering::SeqCst);
        let DeterministicPoint::Proven(reused_truth, reused, reuse_audit) =
            checker.point_truth(&support, point_source, &point).await?
        else {
            anyhow::bail!("cached point unresolved")
        };
        ensure!(
            reused_truth == truth && reused.artifact == original.artifact,
            "point reuse lost polarity or receipt"
        );
        ensure!(
            counter.load(Ordering::SeqCst) == physical + 1,
            "cached negative repeated positive search"
        );
        let journal: Value = serde_json::from_slice(&tokio::fs::read(&reuse_audit).await?)?;
        ensure!(
            reuse_audit != original_audit && journal["reused_from_audit"] == json!(original_audit),
            "reuse journal does not reference producer"
        );
        ensure!(
            journal["attempts"][0]["checked"]["artifact"] == original.artifact,
            "reuse journal lost check receipt"
        );
        let check_path = Path::new(&original.artifact);
        let source_path = format!(
            "{}.lean",
            original
                .artifact
                .strip_suffix(".result.json")
                .context("check receipt suffix")?
        );
        ensure!(
            check_path.exists() && Path::new(&source_path).exists(),
            "producer check receipt or source missing"
        );
        let original_journal: Value =
            serde_json::from_slice(&tokio::fs::read(&original_audit).await?)?;
        ensure!(
            original_journal["truth"] == truth,
            "producer journal polarity mismatch"
        );
    }
    let changed_source = "def problem_spec (f : Nat → Nat) (n : Nat) : Prop := f n = n + 2";
    let point = Point {
        arguments: vec![json!(2)],
        output: json!(3),
    };
    let DeterministicPoint::Proven(truth, _, _) = checker
        .point_truth(&support, changed_source, &point)
        .await?
    else {
        anyhow::bail!("changed source unresolved")
    };
    ensure!(!truth, "point cache reused truth across changed source");
    let higher = "def problem_spec (f : Nat → Nat) (_ : Nat) : Prop := f 1 = 0";
    let point = Point {
        arguments: vec![json!(0)],
        output: json!(0),
    };
    let successful_points = point_cache.entries.lock().unwrap().len();
    for _ in 0..2 {
        let DeterministicPoint::Unresolved(audit) =
            checker.point_truth(&support, higher, &point).await?
        else {
            anyhow::bail!("higher order point should be UNKNOWN")
        };
        ensure!(
            audit.attempts.len() == 2 && audit.truth.is_none() && audit.artifact.exists(),
            "UNKNOWN lost attempts or receipt"
        );
        ensure!(
            point_cache.entries.lock().unwrap().len() == successful_points,
            "UNKNOWN point cached"
        );
    }
    let report = json!({"cold_seconds":cold_seconds,"warm_20_checks_seconds":warm_seconds,"scope":"zero-API exact/point cache and axiom audit regression; not end-to-end speedup"});
    atomic_json(&work.join("benchmark.json"), &report)?;
    println!("cache benchmark {} {}", work.display(), report);
    Ok(())
}

#[tokio::test]
#[ignore = "production persistent Lean REPL smoke, local toolchain only, zero API"]
async fn production_persistent_repl_exact_four_points_with_receipts() -> Result<()> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .context("repository root")?;
    let work = project.join(format!(
        "tmp/production-repl-four-points-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    let support = work.join("support/improved");
    tokio::fs::create_dir_all(&support).await?;
    let gate = MachineGate::lean(Some(1)).await?;
    let build =
        |source: PathBuf, output: PathBuf, lean_path: Option<PathBuf>| -> Result<ProcessSpec> {
            let mut spec = ProcessSpec::new(
                "lake",
                ProcessLimits::new(Duration::from_secs(180), Duration::from_secs(2), 262144)
                    .map_err(anyhow::Error::msg)?,
            )
            .map_err(anyhow::Error::msg)?
            .arg("-d")
            .arg(project)
            .arg("env")
            .arg("lean")
            .arg("-R")
            .arg(project.join("clever-improving"))
            .arg("-o")
            .arg(output)
            .arg(source)
            .env("GIT_CONFIG_GLOBAL", "/dev/null");
            if let Some(path) = lean_path {
                spec = spec.env("LEAN_PATH", path);
            }
            Ok(spec.own_process_group())
        };
    ensure!(
        matches!(spawn_admitted(build(project.join("clever-improving/CleverImports.lean"), support.join("CleverImports.olean"), None)?, gate.acquire().await?).wait().await, ProcessOutcome::Exited { status, .. } if status.success()),
        "CleverImports run-local build failed"
    );
    let problem = support.join("CleverDataset/ImprovedMickey/Problem10.olean");
    tokio::fs::create_dir_all(problem.parent().context("Problem10 parent")?).await?;
    ensure!(
        matches!(spawn_admitted(build(project.join("clever-improving/CleverDataset/ImprovedMickey/Problem10.lean"), problem, Some(support.clone()))?, gate.acquire().await?).wait().await, ProcessOutcome::Exited { status, .. } if status.success()),
        "ImprovedMickey Problem10 run-local build failed"
    );
    let pool = LeanReplPool::start(
        project,
        &work.join("repl-build"),
        support.clone().into_os_string(),
        &gate,
        LeanReplLimits {
            idle_timeout: Duration::from_secs(60),
            ..Default::default()
        },
    )
    .await?;
    let points = [
        (
            "a/a",
            "smoke_a_a",
            "a",
            "a",
            r#"by
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  · intro possible hprefix _hpal
    exact P010.Proof.isPrefixOf_length_le "a" possible hprefix"#,
        ),
        (
            "aa/aa",
            "smoke_aa_aa",
            "aa",
            "aa",
            r#"by
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  · intro possible hprefix _hpal
    exact P010.Proof.isPrefixOf_length_le "aa" possible hprefix"#,
        ),
        (
            "aba/aba",
            "smoke_aba_aba",
            "aba",
            "aba",
            r#"by
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  · intro possible hprefix _hpal
    exact P010.Proof.isPrefixOf_length_le "aba" possible hprefix"#,
        ),
        (
            "a/b",
            "smoke_a_b",
            "a",
            "b",
            r#"by
  intro h
  rcases h with ⟨_hpal, _hlen, hprefix, _hshortest⟩
  exact (by native_decide : ¬ (("a" : String).isPrefixOf "b" = true)) hprefix"#,
        ),
    ];
    let receipt_dir = work.join("receipts");
    tokio::fs::create_dir_all(&receipt_dir).await?;
    for (index, (point_id, target, input, output, proof)) in points.into_iter().enumerate() {
        let positive = point_id != "a/b";
        let contract = if positive {
            format!("P010.Spec.postcondition {input:?} trivial (fun _ _ => {output:?}) {output:?}")
        } else {
            format!(
                "¬ P010.Spec.postcondition {input:?} trivial (fun _ _ => {output:?}) {output:?}"
            )
        };
        let body = format!("theorem {target} : {contract} := {proof}\n#print axioms {target}\n");
        let response = pool
            .check(&body, &format!("{point_id}.lean"), target)
            .await?;
        ensure!(response.ok, "{point_id} REPL rejected: {}", response.output);
        ensure!(
            response.id == (index as u64) + 1,
            "{point_id} response id mismatch: {}",
            response.id
        );
        let trust: Value = serde_json::from_str(&response.trust_report)?;
        ensure!(
            trust[0]["declaration"] == target,
            "{point_id} trust target mismatch"
        );
        ensure!(
            response.output.contains("does not depend on any axioms")
                || response.output.contains("depends on axioms"),
            "{point_id} missing #print axioms output"
        );
        let receipt = receipt_dir.join(format!("{point_id}.json"));
        atomic_json(
            &receipt,
            &json!({"schema":"production-repl-point-receipt/v1","point_id":point_id,"response_id":response.id,"audit_target":target,"trust_report":trust,"output":response.output,"request_body":body,"polarity":if positive {"positive"} else {"negative"}}),
        )?;
        let saved: Value = serde_json::from_slice(&tokio::fs::read(&receipt).await?)?;
        ensure!(
            saved["response_id"] == response.id && saved["audit_target"] == target,
            "{point_id} receipt binding mismatch"
        );
    }
    pool.close().await?;
    ensure!(
        gate.snapshot().active == 0,
        "persistent REPL leaked a Lean lease"
    );
    println!(
        "production REPL four-point receipts: {}",
        receipt_dir.display()
    );
    Ok(())
}
