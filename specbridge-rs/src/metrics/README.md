# Metrics Contracts

The paper reports three independent evaluation channels. They are implemented as
separate Rust modules instead of being represented only by a shared `Evidence`
field.

## 1. `llm_as_judgement.rs`

Purpose: heuristic specification alignment judgment.

Input: `llm_as_judgement::Input`

```json
{
  "stage": "training | independent_evaluation",
  "task": "TaskInstanceInput",
  "candidate_specification": "Lean source",
  "reference_specification": "authorized reference Lean source",
  "dependencies": "DependencyContext",
  "canonical_program": "optional Python source",
  "instructions": "judge contract"
}
```

Output: `llm_as_judgement::Output`

```json
{
  "equivalent": true,
  "explanation": "bounded judgment rationale"
}
```

`equivalent: true` is `Pass`, `false` is `Fail`, and `null` is `Unknown`.
This metric is an LLM heuristic, never a Lean proof.

## 2. `python_validation.rs`

Purpose: executable behavioral validation against fixed typed cases.

Input: `python_validation::Input` contains the task ID, candidate Lean source,
generated `spec_to_python` checker source, and fixed cases. Each case contains
`case_id`, polarity, and serialized typed input/output.

Output: `python_validation::Output` contains one `CaseOutput` per case and an
overall `CaseStatus`:

```json
{
  "task_id": "clever_0",
  "cases": [
    {
      "case_id": "positive-0",
      "positive": true,
      "accepted": true,
      "status": "pass",
      "error": null
    }
  ],
  "status": "pass | fail | unknown",
  "receipt": "checker provenance"
}
```

Python agreement is finite behavioral evidence. It is not a Lean proof.

## 3. `proof_validation.rs`

Purpose: Lean checking of exact positive and negative concrete propositions.

Input: `proof_validation::Input` contains the task, candidate source, support,
timeout, and immutable per-case propositions.

Output: `proof_validation::Output` contains per-case proof receipts and one of
`proved`, `unproved`, `unknown`, or `infrastructure_error`:

```json
{
  "task_id": "clever_0",
  "cases": [
    {
      "case_id": "positive-0",
      "positive": true,
      "status": "proved",
      "proof_receipt": "lean artifact path",
      "diagnostic": null
    }
  ],
  "status": "proved | unproved | unknown | infrastructure_error",
  "receipt": "Lean/toolchain provenance"
}
```

An unproved goal is `Unknown`, not automatically `Fail`. Infrastructure errors
remain distinct. A passed concrete proposition is only finite evidence for that
case, not a whole-program semantic equivalence proof.

The workflow still stores the common `method::workflow::Evidence` representation
for checkpoint compatibility. The three modules own the domain-specific input /
output contracts and convert their results to `Evidence` at the boundary.
