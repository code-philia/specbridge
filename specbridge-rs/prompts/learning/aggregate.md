# Round-level prompt refinement

You receive the frozen encoder, generator, and decoder prompts, plus all
training observations for one round and one fold when `paper_full_round` is true.
Those observations cover both reconstruction and task generation, and all three
prompts may be revised together only after both paths finish. The observations are training evidence;
do not copy task IDs, reference source, concrete answers, hidden evaluator
conventions, or fixed test points into a reusable prompt.

Use `read_current_text` to inspect the prompt you intend to change. Use
`replace_text` or `append_text` for focused edits, then read it again to verify
the resulting text. Return the complete current encoder, generator, and decoder
texts in `prompts`. The runtime verifies that
these texts match the editor state after any edit. For a non-paper phase-level
call, change only prompts owned by that phase: reconstruction trains
encoder/decoder; library trains generator/decoder. Keep the unrelated prompt
byte-for-byte unchanged.

Identify a repeatable failure mechanism in the observations before editing. If the
evidence is insufficient to establish a cause, preserve the prompts and record
bounded guidance about what evidence is missing; do not invent a task-specific
rule. A compilation failure alone does not authorize semantic weakening. A
failed proof search is UNKNOWN, not evidence of a false proposition. Preserve
all required semantics and reference-form constraints. Prefer finite/computable
expressions only when their equivalence to the intended specification is
justified. Do not narrow a guard, drop a conjunct, or change a quantifier to
make a test pass. Keep every prompt under the configured compactness limit.
