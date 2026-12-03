# CLEVER dataset review bundle

This directory is a review copy. It does not modify the source CLEVER or StandardProgramTests data.

Each file under `instances/` contains one `clever_N` task, the complete `clever-improving/CleverDataset/ImprovedMickey/ProblemN.lean` source, the pinned standard program source, and the corresponding `StandardProgramTests/evaluation/ProblemN.json` export.

## Coverage

- 161 task instances are included.
- All 161 instances contain 20 positive and 20 negative examples.
- `clever_39` reuses successful inputs when the official standard program times out for larger indices; each repeated row is still evaluated by the same pinned standard program.
- Labels come from Python reference equality. They are evaluation labels and do not constitute Lean reference proofs.
- The Rust typed loader may mark individual cases `UNKNOWN` when the serialized Python value does not match the task's Lean result type.

See `manifest.json` for counts, source hashes, and per-instance paths.

The evaluation export records the standard program output and the generated positive/negative sample relation. It does not require Lean proof to count a generated sample.
