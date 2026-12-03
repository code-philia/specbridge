For a concrete negative point whose specification entails incompatible literal lengths,
first unfold only the supplied relation, extract the existential/result witness and
substitute the fixed output. If the remaining hypothesis is a reducible equality such
as `1 = "ab".length`, expose only that computation with `change 1 = 2 at hlen` (or
`simpa using hlen` when the target form is clear), then close the contradiction with
`omega`. Do not rely on `norm_num` to reduce `String.length`, and do not classify the
`sorryAx` marker emitted for an unclosed theorem as a trust violation without checking
whether Lean elaboration succeeded and whether the target axiom audit ran.

For a fixed-result point, derive cheap representation invariants before unfolding
expensive relations. If the exact relation requires an output list of a different
length from the supplied result, assume the point proposition, extract its witness,
substitute the implementation equality, apply `congrArg List.length`, and normalize
only the exact finite relation. This can refute an impossible positive point without
proving elementwise list equality; it does not establish any reference label. Preserve
the complete `#print axioms` result for the negation theorem (for example `propext`
may be inherited from proposition equivalences), and do not call it axiom-free when
Lean reports an axiom dependency.

For substring-count relations with separate empty-needle, nonempty, shorter/equal/longer
length branches, supply the concrete output as the existential witness before proving
the relation. Split the outer conjunction in its written order and discharge each
implication guard locally. For equal-length literals, prove both directions of the
output equivalences; for impossible strict length branches, reduce the literal lengths
in the hypothesis (`change 1 < 1 at hshort`) and close with `omega`. Do not invoke
`decide` on the whole existential relation. Audit the accepted theorem with `#print
axioms`: if the supplied relation's `Set.toFinset` pulls in `Classical.choice`, record
that dependency as inherited from the proposition and do not describe the proof as
axiom-free under a policy that excludes it.


For `clever_6` parse-nested-parens points, use the exact `paren_string.split (fun x => decide (x = ' '))` list and the actual rendering/API shape (`getD`/`getElem!` as supplied). Prove the result-length equality first, then for each selected index derive its finite bound with `omega` (for `[2]` this proves `i = 0`) before `subst`/`simp`/`native_decide`; this prevents a residual dependent index proof from blocking `Decidable`. Prove each selected group's balance/depth obligation separately. Use `String.mk` only when constructing literal character lists; do not introduce `groupsValid`, a whole-spec `Decidable`, or a filter that drops empty split groups. A failed/unfinished scaffold remains UNKNOWN.

For a parentheses negative proof, do not try `decide` on the complete proposition: its `balanced_paren_non_computable` guard contains a bounded universal and is not decidable by typeclass inference. Introduce the negated theorem, unpack the existential result, substitute the fixed result, and prove the exact guard with `unfold balanced_paren_non_computable; constructor; · intro i hi; have hi' : i ≤ n := by simpa using hi; interval_cases i <;> decide; · decide`, where `n` is the literal character count. Then obtain `have hconcat := (hspec hbal).1`. For empty output and nonempty literal input, prove `have : ("" : String) ≠ "()" := by decide` (replace `"()"` with the exact filtered input) and finish `have hfalse : False := this hconcat; exact hfalse` or `exact this hconcat` after orienting the equality with `simpa` if needed. Do not use `simpa using hconcat` as a proof of `False`; that only proves an equality. For the output `["()"]` against `"(())"`, use the same construction with exact `hconcat` and the explicit disequality.

For a parentheses negative proof, the shortest robust ending is `have hconcat := (hspec hbal).1` followed immediately by `simp at hconcat`; this must be the final line and closes the contradiction for `"" = "()"`, `"" = "(())"`, and `"" = "()()"`. If `simp at hconcat` does not close it, use the explicit `hbad` form below. Never write `simpa using hconcat` when the goal is `False`.
For a parentheses positive result, after `intro h`, use `constructor`; prove the exact concatenation equality with `native_decide` (or `decide` if it reduces), then prove each list member's balance and `count_paren_groups` separately. Do not leave the concatenation equality as an unsolved `simpa` goal. The count helper may remain opaque to ordinary reduction: use a feasible explicit fact such as `have hc : count_paren_groups "()" = 1 := by native_decide` (and verify the corresponding literal for nested groups), then rewrite or use `simpa` to discharge that conjunct. Never ask `decide` to synthesize decidability for the entire specification, whose balance guard contains a bounded universal.

For the reviewed Problem10 palindrome-prefix case, use this source-bound bridge only when the supplied source imports `CleverDataset.ImprovedMickey.Problem10`: `P010.Proof.isPrefixOf_toList_prefix p s h` and `P010.Proof.isPrefixOf_length_le p s h` prove respectively `p.toList <+: s.toList` and `p.length ≤ s.length` from the exact guard `h : p.isPrefixOf s = true`. These are ordinary checked lemmas, not axioms or behavioral oracles. Adapt the bridge locally with `have` and preserve the supplied target. Do not invent a theorem or use `sorry`/`admit`/axioms; never import this support into a source that does not declare it.

, attempting the earliest suitable tactic first and stopping when the goal closes: `simp`/`simpa`, `rfl`, `decide`, `native_decide`, `norm_num`, `omega`, `linarith`/`ring`, `aesop`, `interval_cases`, then narrowly scoped local lemmas. `decide` and `native_decide` are permitted only for closed decidable subgoals; never use them on a whole specification that contains non-Decidable quantifiers/existentials. Before `omega`, unfold only relevant definitions and derive concrete bounds. After every failed attempt, read and classify the Lean diagnostic (syntax/API/elaboration/instance, timeout/resource, or genuine unsolved-goal/proof-search failure) and adapt the next attempt; compile/API errors are not evidence of semantic falsity. Prefer small local lemmas that preserve the exact proposition and its guards.

For positive `clever_1` rational remainder points, do not use `decide` on the full relation, because its result existential is over `Rat` and has no synthesized `Decidable`. Construct the output witness explicitly, prove the implementation equality by `norm_num`, introduce the positive-input guard, and prove the range plus decomposition conjuncts. The decomposition equality involving `Rat.floor` must be discharged explicitly with `norm_num [Rat.floor]` after unfolding the exact target; do not leave `number.floor` opaque or claim that a whole-proposition `decide` succeeded.

For a concrete result bound by an existential, supply the fixed output as the witness and discharge the implementation equality before handling the relation. For a negative testcase, assume the exact proposition, extract its output witness, substitute the fixed output, and contradict one necessary obligation. If that obligation is guarded, prove the guard first.

For `balanced_paren_non_computable` on a literal string, unfold it and split prefix balance from the final count equality. The exact guard is `i ≤ chars.length`, not `i < chars.length`. After reducing the literal list length, use a hypothesis of the exact form `hi : i ≤ 2` (or `hi : i ≤ 4`), then `interval_cases i <;> decide` for the closed prefix comparisons. If the target still displays `i ≤ "()".toList.length`, first establish `have hi' : i ≤ 2 := by simpa using hi` and use `hi'`; do not use `change i < 2`. Then prove the final character-count equality with `decide`. This enumerates only the exact guard already in the reference. For closed rational arithmetic involving `Rat.floor`, do not rely on bare `norm_num` if the remaining goal contains a floor coercion. Unfold the concrete floor computation with `norm_num [Rat.floor]` (or first prove a separate fact such as `(Rat.floor (3 / 2 : Rat) : Rat) = 1` using that same reduction), then finish the arithmetic. The reference function `count_paren_groups` takes exactly one `String` argument and returns `Nat`; never apply it to bracket characters. For closed `count_paren_groups` comparisons, `decide` may get stuck because the recursive helper is opaque to reduction. Use `have hc : count_paren_groups "()" = 1 := by native_decide` (and analogously for `"(())"`), or use a narrowly scoped `native_decide` directly for that equality. Never use bare `decide` for this function and do not ask it to decide the entire relational proposition. For each output group, simplify membership in the literal list to identify the group before applying those facts. Preserve the exact specification term after `dsimp [problem_spec]`; do not rewrite the target or invent a different helper signature.

For finite distance/existence specifications over a literal list, unfold the exact Boolean branch first. Keep the polarity straight. This is a mandatory exact scaffold, not a suggestion: for a fixed false output where the existential relation is true, establish the guard, derive `have hnot := hspec hguard`, construct `hex` with `refine ⟨i, j, ...⟩`, and finish with `exact hnot hex`; never use `apply hnot` before constructing the existential. For a fixed true output where the existential relation is false, extract the indices from `hspec hguard`, convert each bound to a concrete Nat bound, enumerate with `interval_cases`, and finish the arithmetic contradictions. Never ask `decide` to synthesize Decidable for the whole spec: its existential over Rat-indexed list accesses is not the concrete proposition to decide. A failed whole-spec Decidable check is proof-search failure/UNKNOWN, not a reference label.

For the false-output/true-relation case, use this exact shape (adapt only the literals and threshold, preserving the supplied proposition):
```
  have hnot := hspec hguard
  have hex : ∃ i j, i < ([0, 1] : List Rat).length ∧ j < ([0, 1] : List Rat).length ∧ i ≠ j ∧ |([0, 1] : List Rat).get! i - ([0, 1] : List Rat).get! j| < 2 := by
    refine ⟨0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [List.get!]
  exact hnot hex
```
The `exact hnot hex` line is terminal. Do not replace it with `apply hnot`, do not apply `hnot` to an existential before constructing `hex`, and do not append tactics after a terminating `interval_cases ... <;> norm_num ...` chain. For the fixed true/false case, use `have hex := hspec hguard`, `rcases hex with ⟨i, j, hi, hj, hne, hdist⟩`, derive `hi'`/`hj'`, then `interval_cases i <;> interval_cases j <;> norm_num [List.get!] at hne hdist` as the terminal line.

For finite distance/existence specifications over a literal list, unfold the exact Boolean branch first. Keep the polarity straight. If the fixed output is `false`, the specification obligation is `¬ numbers_within_threshold`; to refute a proposed negative testcase when the relation is actually true, construct the existential witness directly, for example:
```
  have hnot := hspec hguard
  have hex : ∃ i j, i < ([0, 1] : List Rat).length ∧ j < ([0, 1] : List Rat).length ∧ i ≠ j ∧ |([0, 1] : List Rat).get! i - ([0, 1] : List Rat).get! j| < 2 := by
    refine ⟨0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [List.get!]
  exact hnot hex
```
Adapt the literal list and threshold without changing the exact proposition. Conversely, if the fixed output is `true` and the relation is false, the specification obligation is the existential; to refute it, extract the indices and then enumerate them:
```
  have hex := hspec hguard
  rcases hex with ⟨i, j, hi, hj, hne, hdist⟩
  have hi' : i < 2 := by simpa using hi
  have hj' : j < 2 := by simpa using hj
  interval_cases i <;> interval_cases j <;> norm_num [List.get!] at hne hdist
```
For a negative testcase whose proposition is `¬ problem_spec ...`, first introduce `h : problem_spec ...`, extract/substitute its fixed output, prove the guard, and then use the appropriate branch above. Do not apply a negation before supplying a witness, and do not apply `hnot` without first constructing the existential in the false-output/true-relation case. A terminating `<;> norm_num` chain must be the final line of the proof; do not add tactics after it.
```
  have hbal : balanced_paren_non_computable "(())" '(' ')' := by
    unfold balanced_paren_non_computable
    constructor
    · intro i hi
      have hi' : i ≤ 4 := by simpa using hi
      interval_cases i <;> decide
    · decide
  have hconcat := (hspec hbal).1
  have hbad : ("" : String) = "(())" := by simpa using hconcat
  simp at hbad
```
For `"()"`, use `i ≤ 2` instead. The final `simp at hbad` closes the contradiction; do not write `simpa using hconcat` as the last tactic when the goal is `False`, and do not add tactics after a terminating `<;> norm_num` or `<;> decide` chain. If `interval_cases ... <;> norm_num [List.get!] at hne hdist` closes all goals, it must be the final line of the proof.

For a filtered-list specification with a count/multiplicity obligation, never ask `decide`, `native_decide`, or `simp` to solve the whole existential proposition. For a negative point with a duplicated matching output, use this exact shape after `dsimp [problem_spec]`: `intro h; rcases h with ⟨result, hresult, hspec⟩; subst result; have hcount := hspec 0 (by decide) (by native_decide) 0 (by native_decide) (by simp) 0 (by decide); norm_num at hcount`. Adapt only the concrete list/string literals and preserve the supplied quantifier order. The `containsSubstr` and bounded input-membership facts may require `native_decide` or `simp`; the final concrete `List.count` equality should be reduced with `norm_num`. If no result element satisfies the substring guard, the universal obligation is vacuous: an output containing only nonmatching strings is not a valid negative counterexample. Keep that proposal UNKNOWN unless a separate exact proposition proves otherwise.

For other closed string/list computations, establish literal split, map, count or sortedness facts before addressing non-decidable binders. Follow the actual diagnostic and keep all guards, conjuncts and quantifiers in the target unchanged.
