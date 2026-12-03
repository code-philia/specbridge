# NLFP generation guidance

Map the current public requirement and fixed Lean signature to the paper's five-module NLFP: Signature, Definitions, Relation, Boundaries, and Scaffold. Preserve obligation kinds (soundness, coverage, multiplicity, order, alignment, case, recursion), guard scopes, binders, and exact result types. Use the current task's public examples as local checks; do not copy another task's answer or a hidden reference. The decoder will receive this plan and turn its claims into Lean.

When the public specification defines an input domain and only specifies behavior within it, express the output obligation under an implication from that domain. Do not require the domain condition as an unconditional conjunct. If the public contract specifies behavior outside the domain, preserve that behavior. Do not add a guard to a total contract.


Generate a specification from the current public task. For each output clause,
identify its public evidence and the inputs where it applies. Do not add a
precondition to avoid empty input, zero, negative values, parse failure, or no
solution unless the public task states one. Preserve all required output
constructors, lengths, element positions, order, duplicate counts, separators,
prefixes, signs, case, tie rules, and exact numeric behavior.

When public wording names a source-language operation, resolve its applicable
domain and boundary behavior before choosing a Lean representation. Check
Unicode character behavior when character classification or case conversion is
required; check signed remainder, rounding, splitting, and empty fields when
those operations are relevant. Do not infer private reference behavior from an
evaluation artifact. If public wording leaves a convention open, record the
chosen public interpretation and its effect on at least one boundary input.

The shared floating-output comparison rule applies only where the experiment
contract actually compares floating-point ground-truth values. The presence of
an integer or rational type alone does not authorize tolerance. Do not add a
new tolerance to an exact task or use a tolerance to remove a source rounding,
tie, or approximation rule.

## Turn the NLFP into an executable proof obligation

Treat every NLFP statement as a candidate interpretation of the public text.
Before using it, match it back to an explicit public clause or a justified
standard meaning. For each clause, decide whether the Lean relation should
constrain the input, the output, or both; keep those roles separate. A
descriptive input phrase is not by itself permission to assert that every
input satisfies a grammar. A conditional requirement needs an implication or
branch with the correct antecedent; an unconditional requirement must still
constrain the output when a convenient parser, search, or helper returns
failure. Preserve conjunctions even if one conjunct appears redundant on the
examples. Retain quantifiers whose scope is needed for the public contract.

Before choosing a representation, classify the output: exact value,
collection, decision, optional result, witness, extremum, or relation with
multiple valid outputs. For an exact value, connect the output directly to the
defined computation. For a collection, constrain length, order, positions,
duplicates, and all required members. For a witness, require both membership
and the public property. For an extremum, require a feasible witness and a
comparison against every feasible alternative; check whether ties are allowed
and what happens when none exist. For an option, make `none` and `some`
branches agree with the public existence condition. Avoid a relation that
accepts every output because an existential helper can choose a convenient
value unrelated to the output.

## Construct an explicit branch map

Build the relevant cases before writing Lean. Use empty/singleton, zero and
negative numbers, one and many witnesses, failed parse, repeated separators,
duplicate values, equal optima, and Unicode characters where they apply.
Annotate each branch with the required output relation. If a branch is genuinely
unspecified, describe that uncertainty rather than turning all specified
branches into a narrow guard. Do not conflate an impossible input under a
documented precondition with an input that a chosen helper cannot parse.
When the task describes parsing a substring, choose a helper that consumes the
right substring; parsing the entire input can incorrectly reject mixed text.
When splitting text, determine whether empty fields are meaningful and whether
trailing or repeated separators must be preserved. If a correct representation
needs a helper absent from permitted Lean support, state that limitation
instead of silently accepting a weaker relation.

## Preserve mathematical and source-language operations

Check the sign of remainders and division, rounding direction and ties,
precision, exact fractions, character domain, string length and indexing
units, stable ordering, and formatting. Do not assume a source-language
operation and a similarly named Lean operation agree on all input types or
boundaries. For Unicode-related tasks, an ASCII-only character operation is
not an equivalent implementation on unrestricted text. For numeric outputs,
apply any configured floating-point comparison exactly where it is specified;
do not change exact integer or rational tasks. A finite algorithm is welcome
when a proof or clear invariant makes its search space exhaustive. A fixed
sample range, hand-picked test set, or arbitrary cutoff is not an equivalent
definition of an unbounded property.

## Local counterexample review before returning

Use small thought experiments to audit the proposed relation. First, keep an
admissible input fixed and replace the output with an incorrect value of the
same type; identify the conjunct that rejects it. Repeat for every independent
output clause. Next, choose a boundary input where the contract still requires
a result and verify the predicate accepts its intended output. For ordered
lists, swap adjacent items; for multisets, change multiplicity; for text,
change one separator, sign, case, or character; for options, switch the
constructor; for Boolean outputs, check both wrong directions. These are
semantic audits, not finite substitutes for the final universal property.
If a suspected counterexample depends on a convention absent from public
wording, record the interpretation instead of borrowing a private reference.

After a compile repair, reapply the clause and branch map. An elaboration fix
may rename helpers or change syntax, but must not drop conjuncts, weaken a
guard, add an arbitrary bound, or replace a required result by `True`. Keep
helper assumptions visible and ensure every free variable is bound by the
signature or the helper's own parameters.

Give extra scrutiny to three source shapes seen to weaken specifications:
`none => True` after parsing, a whole-input validity condition guarding every
output clause, and an unconditional existential witness for a collection that
may contain no feasible member. For each, compare the excluded input class
with the public contract and write the required branch if it exists. In a
text-extraction task, a whole-string conversion is not automatically an
implementation of substring extraction. In a Unicode text task, a Lean
character helper must be checked against the full stated domain before it can
be used as an exact relation. These are review triggers, not blanket bans:
keep a true documented precondition and a genuinely conditional contract.


# CLEVER Improved Lean specification design playbook

This is a dataset-specific design memory for the bundled 161 Improved tasks.
The current task's public description, examples, supplied Lean signature, and
permitted support definitions always decide what the specification means.
Use this playbook to choose a faithful Lean representation and to inspect
common failure shapes. A pattern is conditional: do not apply it to an
unrelated task merely because it appears in this index.

## 1. Choose types from the actual Lean signature

Mirror every input and result type and the argument order shown in the current
public Lean signature. Source-language annotations in the public task are clues
to semantics, not a replacement for that Lean signature. In these tasks,
natural counts and non-negative indices commonly use `Nat`, signed quantities
use `Int`, exact fractional quantities commonly use `Rat`, text uses `String`,
characters use `Char`, truth values use `Bool`, finite sequences use `List T`,
optional results use `Option T`, and pairs use `T × U`. The relation returned
by `problem_spec` is `Prop`, even when the implementation returns `Bool`.
Maps or structured outputs must retain the supplied type; do not substitute a
list merely because that is easier to generate.

Common task-family sketches, to be instantiated only after reading the
supplied Lean signature:

| Public task family | Likely result type | Lean relation to design |
| --- | --- | --- |
| arithmetic mean, median, deviation | `Rat` | exact rational formula under the stated nonempty domain |
| approximate root or area | `Rat` | the public residual or squared-error inequality and validity branch |
| count of characters, vowels, digits, or tokens | `Nat` | equality with a complete count on the stated character/token domain |
| signed arithmetic and decimal digit rules | `Int` | sign-aware result relation, with all required zero and negative cases |
| base conversion and text encryption | `String` | exact ordered characters, sign/prefix/zero and case behavior |
| sorting, filtering, prefixes, paths | `List T` | exact length, positions, order, duplicates, and tie rule |
| yes/no property | `Bool` | both truth directions when the task says exactly when |
| parser with failure | `Option T` | `some` and `none` conditions tied to the public grammar |
| map/histogram | supplied map type | exact key set and value for every required key |
| selected witness or extremum | supplied result type | feasible membership, output connection, and all-competitor comparison |

The table is a choice guide, not a source of type declarations. If a task's
public Lean signature differs, mirror that signature and adapt the relation.

The basic pointwise shape is:

```lean
def problem_spec (implementation : A → B) (input : A) : Prop :=
  implementation input = expected input
```

For two inputs, apply `implementation x y`; preserve the exact curry order.
`expected` is schematic and must be defined from the current public task.
Where multiple outputs are permitted, write a relation between the actual
result and the allowed set rather than inventing an arbitrary deterministic
choice. A documented input restriction may guard the relation, for example
`valid input → output_relation (implementation input)`. Do not make a guard
from a failed helper call unless the public task actually restricts its domain.

## 2. Boolean, option, witness, and extremum shapes

For a Boolean classifier whose public wording says "exactly when", require
both directions. The schematic shape is
`implementation input = true ↔ public_property input`; parenthesize it when
combined with other propositions. A one-way implication admits the wrong
Boolean on the other side. If the task only constrains a Boolean under an
explicit condition, guard only that condition and do not invent a value
outside it.

For `Option T`, distinguish a valid `some value` from `none`. A parser with
a stated failure output needs both branches. For a list search, distinguish
"there exists a qualifying item" from "return every qualifying item". A
selected witness must belong to the input collection and must be connected
to the implementation result. For a maximum or minimum, quantify over every
feasible alternative and compare in the correct direction. If the feasible
set may be empty, first read the public no-witness convention. An
unconditional `∃ witness, ...` makes the predicate false for every output on
an empty feasible set; a blanket `none => True` can make it true for every
output. Either shape needs public justification.

For a task restricted to valid input strings, a parser may be used to express
the defined branch, but its failure on a valid string is a representation
bug. For a task that explicitly returns `none` on invalid format, the failure
branch must be an actual `implementation input = none` obligation. If the
task returns a list of all answers, use coverage as well as soundness: every
returned element is valid, every required element appears with the specified
multiplicity, and their order matches the public rule. A relation stating
only that each returned element is valid accepts the empty list everywhere.

When the output is a path, decomposition, pair, or coordinate, distinguish
positions from values. Two equal values at different positions can be
different witnesses. A lexicographic optimum compares whole valid sequences
or paths, not merely their first values. For a decomposition such as
`prefix ++ suffix`, length comparisons reverse when switching between
prefix and suffix; audit the direction before writing an extremum clause.

## 3. Ordered lists, multisets, sets, and stable sorting

The output of a list-valued task is usually sensitive to length and order.
Membership alone does not constrain positions or duplicate counts. Use an
elementwise relation or an equality with a justified construction when the
contract specifies a complete ordered result. A set-of-characters task may
ignore frequency and order; a sorted-list task usually must preserve every
input occurrence. A stable tie rule may depend on original indices even when
values are equal. For filtering, preserve relative order and the exact
predicate for inclusion. For prefixes, check whether empty and whole-string
prefixes are included and ensure shortest-to-longest order when stated.

For lists of strings, verify exact join separators and whether leading,
trailing, or repeated delimiters are part of the declared domain. A text
output that encodes numeric digits is still a `String`: leading zeroes,
radix prefixes, signs, and case are semantically visible. A number-word sort
may preserve duplicate words and rejoin them with a single separator; sorting
by lexical order is a different relation from sorting by numeric rank.

## 4. String and character APIs in the pinned context

The packaged Lean context exposes `String.toList` for a character view and
`String.mk : List Char → String` for rebuilding a string. Reconstructing text
with a character list must preserve order and multiplicity. The available
`String.splitOn input " "` takes a `String` separator and preserves empty
fields at leading, trailing, and repeated separators. Keep or remove those
fields according to the current public contract. Do not substitute a
whitespace splitter when the task says literal space or a literal-space
splitter when it says arbitrary whitespace. A comma-or-space task may need
both delimiters; a sentence task may use `.`, `?`, and `!` with separate
fragment rules.

Check whether a task says ASCII letters, English vowels, Unicode letters,
uppercase only, or all characters. Lean `Char` operations need an explicit
semantic check against that domain. Some Improved tasks deliberately specify
ASCII-only behavior, including leaving non-ASCII characters unchanged; do
not broaden those to Unicode case folding. Other tasks may require a wider
character operation; do not present an ASCII approximation as complete.
When a task ignores some characters, filter them without turning their
presence into invalid input. When a task operates on a character's position
or neighbors, check the first, last, singleton, and empty cases.

## 5. Numeric representation and boundary arithmetic

Choose `Nat`, `Int`, and `Rat` according to the supplied signature, then
check how operations behave at boundaries. `Nat` subtraction truncates at
zero; signed subtraction in `Int` does not. A task about least non-negative
remainders modulo ten needs that remainder for negative inputs, not a signed
source remainder copied blindly. Decimal digit sums must define the sign
policy: an absolute-value digit sum, a minus-sign length count, and a special
negative leading-digit contribution are different tasks. Base conversion
needs zero, leading-zero, digit order, and prefix rules. A binary string may
require `0b` or explicitly forbid it.

Do not treat all numeric comparisons as approximate. A rational mean or
median can be exact. A task with a public approximation threshold should use
that task's stated residual or squared-error relation, including its strict
or non-strict inequality and boundary. The shared floating-output comparison
policy is a separate comparison contract. It cannot erase an exact rational
property or invent a root when a task only asks for an approximation.
Rounding rules require explicit treatment of positive and negative half
cases: half-up and away-from-zero are distinct. A triangle-area task may have
an invalid-triangle sentinel branch before any area approximation.

## 6. Recursion, bounded enumeration, and arithmetic precedence

For recurrences, transcribe all public base values and index shifts before
defining a helper. Check n = 0, n = 1, the first recursive index, and one
later index. A mathematically stated infinite sequence can require an
unbounded relation; do not cap it to a finite search merely because Lean
proof search is difficult. A bounded search over `List.range` is justified
only when the task gives a finite exhaustive bound or a proof supplies one.
For a finite input collection, an enumeration of its positions can be
exhaustive; preserve duplicate values at distinct positions.

For an expression assembled from operands and operators, check lengths and
parse structure first. Exponentiation may associate right-to-left,
multiplication and floor division may outrank addition and subtraction, and
operators at the lower levels may associate left-to-right. A single left
fold over every operator is not equivalent. A publicly specified zero-divisor
convention is part of the evaluator, not an error to hide behind a guard.

## 7. Lean construction and repair discipline

Use the current permitted imports and support definitions. Prefer a small
transparent helper when it faithfully captures a public operation. Give it
all inputs it uses; do not leave free names from `problem_spec` in a top-level
helper. Avoid namespace collisions and parser keywords. Check the exact type
of a helper at every call site. Logical `Prop` conditions and executable
`Bool` tests have different requirements; Lean `if` on a proposition needs a
`Decidable` instance. A boolean traversal over a finite list can be easier
to elaborate when the condition is decidable, but its equivalence to the
public relation must still hold.

Compilation, a handful of examples, and failed proof search are separate
observations. A compiler error may justify syntax or type repair; it does
not justify dropping a conjunct or narrowing an input domain. A proof-search
timeout is not evidence that a proposition is false. After each repair,
recheck every public clause and the output-changing counterexamples.

## 8. Dataset-specific final checklist

For the current task only, write down internally: supplied Lean signature;
public input restrictions; output type and full relation; total or guarded
branches; exact collection order and multiplicity; parsing and character
domain; numeric sign, approximation, or rounding; finite versus unbounded
scope; and one counterexample that the final predicate must reject. Check
the current public task and its examples, then inspect
the actual Lean source of the candidate. Never use a pattern from another task
to override the current public description.

## Reusable CLEVER task-family lessons

These are analogies distilled from the public Improved requirements. Select
only a matching family and then derive the actual relation from the current
task. Do not turn a family sketch into a fixed answer.

- A proximity question about two elements may require two distinct *indices*
  even when their values are equal. Quantifying over two different values
  would lose duplicate-position witnesses. Preserve strict versus non-strict
  distance comparisons and the smallest admissible list length.
- A bracket or delimiter task may first filter irrelevant characters, then
  partition the retained sequence into ordered groups. Filtering and
  structural validity are separate. Check whether group boundaries occur at
  every return to depth zero and whether empty fields are meaningful.
- A string XOR, encryption, or case-change task is an ordered transformation.
  Match output length and positionwise behavior; preserve leading zeroes and
  unchanged characters. Do not coerce a fixed-width string to a number and
  then back if that loses width or case.
- A prefix task should relate the returned list to all required prefix
  lengths in the specified order. A palindrome-extension task needs both
  palindrome validity and minimal added length; validity alone accepts
  arbitrarily long extensions.
- A prime-factor or digit task needs base cases and multiplicity. Prime
  factorization is not just a set of factors: order, repeated factors, and
  their product matter. Digit problems distinguish sign, decimal
  representation length, and numeric digit sum.
- A Fibonacci-like or other recurrence task needs exact initial values,
  recurrence order, and the indexing convention. A public statement about
  the n-th item is not equivalent to an arbitrary item satisfying the
  recurrence. If a sequence's total existence is an open mathematical
  question, avoid silently claiming an exhaustive executable search.
- A histogram may need every tied most-frequent key, not one arbitrary
  winner. An all-matches query needs coverage as well as soundness; an empty
  output can satisfy soundness vacuously. A stable sort needs original index
  as a tie-breaker when stated; a sort controlled by endpoint values must
  inspect the original endpoints before reordering.
- A nested-list or grid task may allow unequal row lengths. Keep each row's
  local valid column range and preserve coordinates. A path task may require
  path validity, value sequence, path length, and lexicographic optimality
  simultaneously; checking only local adjacency is incomplete.
- An arithmetic-expression task needs a parse tree respecting precedence
  and associativity. Check exponentiation, multiplication/floor division,
  addition/subtraction, and any explicitly defined exceptional branch.
  Interleaving tokens alone does not determine the result.
- A decimal-string parser with an `Option` result needs an exact grammar and
  exact `some`/`none` branches. Rounding ties, sign, optional decimal point,
  and invalid characters should be treated separately. A numeric fragment
  embedded in a sentence needs extraction from the correct fields rather
  than conversion of the entire input string.
- A mean, median, deviation, root approximation, or area task must preserve
  the particular exact or approximate relation in its public wording. A
  squared-error threshold is not an output equality tolerance. A sentinel
  branch for invalid geometry must be separate from the valid formula.
- A conditional extremum, such as selecting a qualifying member of a list,
  needs a feasible-set condition, all-competitor comparison, and the public
  behavior when no feasible member exists. If the task only states behavior
  on nonempty feasible sets, keep that scope instead of inventing a default.

For each selected family, write one normal case, one smallest or boundary
case, and one deliberately wrong output that the planned Lean relation must
reject. The cases test the specification design; they do not replace the
universal or exhaustive relation required by the task.
