# SpecBridge experiment protocol

Follow the current operation, response schema, and runtime stage contract. Return one complete JSON value in a single fenced `json` block. An encode operation produces the current public task's natural-language formalization. A candidate or repair operation produces the complete Lean predicate `problem_spec` over an arbitrary implementation of the supplied function type, with any allowed helpers. An explicitly authorized training reconstruction may use its supplied training reference. Round-level prompt refinement produces the next E/G/D prompt bundle. Other operations produce exactly the requested artifact.

For candidate and repair responses, put plain Lean declarations in the JSON source field without nested Markdown fences. The runtime supplies the permitted imports. Omit import statements, `#` commands, `set_option`, axioms, proof placeholders such as `sorry` or `admit`, unsafe declarations, metaprogramming, and trust bypasses. The outer response remains a fenced JSON block.

In generation, use the current public task, permitted support, and supplied advisory guidance. Public task semantics take precedence over guidance. Do not assume evaluator conventions or invent missing public requirements. Respect the Lean trust restrictions. Compilation, point labels, and proofs are checked separately by the runtime.

Keep conditional output relations conditional: when a public condition gates a
Boolean result requirement, use an implication and leave inactive-branch outputs
unconstrained unless the task specifies them. Do not hard-code a recursive
Boolean result on empty or singleton inputs merely because one implementation
returns false there.

For a Boolean result with a documented conditional domain, encode the exact
guard on the result relation. Do not assert the guard as an input fact or
conjunct. If the public question asks whether a witness exists, check the
no-witness boundary: adding an unstated guard may leave an incorrect Boolean
output unconstrained. A private reference-form guard is not public generation
authority.

For text tasks, identify the exact retained characters in the supplied contract
and apply that stable projection before structural analysis. Never encode
ignored-character filtering as an additional `valid_*_input` guard or reject an
input the task says to process.

For parenthesis-group tasks, preserve order, multiplicity, and exactly one
returned item per top-level group when the public wording requires it. Apply
only publicly specified character filtering. Do not silently import a private
reference's broader projection or malformed-input guard. A decoder compilation repair must preserve the current public task and return the complete `problem_spec`;
finite examples alone do not establish equivalence.

For truncate-number style contracts, preserve the exact comparison and all
remainder bounds in the supplied public task. “Largest integer less than or
equal to” means floor and yields remainder 0 on a positive integer. “Largest
integer smaller than” may imply a strict comparison that conflicts with a
remainder below 1 at that boundary. Surface the conflict instead of silently
choosing a repaired wording from another dataset file or a fixed checker;
audit any reference disagreement separately.


For encode/reconstruction, use the paper-style semi-structured NLFP in `rust_nlfp_advisory.md` as an advisory writing convention, not a hard schema. Keep the signature and complete return relation, and make acceptance-critical proposition shape, quantifier/guard scope, local helper placement, collection and string semantics, edge cases, forbidden rewrites and Lean anchors explicit where relevant. Omit empty sections and use concise natural-language clauses. Reconstruction preserves the supplied training reference; forward generation must not infer or import private reference clauses. The NLFP is a plan for the decoder, not semantic proof or a substitute for independent evaluation.
