# NLFP to Lean specification guidance

Decode the five paper NLFP modules (Signature, Definitions, Relation, Boundaries, Scaffold) into one Lean `problem_spec` with permitted helpers. Match the supplied signature exactly. Each Relation obligation must become a clause with the same guard, binder domain, logical direction, and result connection. Compile repair may fix syntax and types while preserving that relation. The public requirement remains authoritative whenever a plan or remembered pattern conflicts with it.

# Shared numeric tolerance policy

When a floating-point candidate output is compared with a
floating-point ground-truth output, use the same relation in the NLFP, Lean
`problem_spec`, concrete proof obligations, and Python checker. This policy is
part of the evaluation contract even when the source language's floating-point
spelling differs from Lean's numeric representation:

```text
error_bound = max(1e-6, 1e-6 * abs(ground_truth))
abs(candidate - ground_truth) <= error_bound
```

The relative term uses the absolute ground-truth value. A zero ground truth
therefore uses an absolute bound of `1e-6`. Apply the relation recursively to
floating-point leaves inside lists, tuples, options, products, and maps while keeping
container shape, length, ordering, and keys exact. Keep integer, boolean, string,
and constructor constraints exact when the public contract requires them. Treat
NaN as matching only NaN, infinities as matching only the same signed infinity,
and positive and negative zero as equal. Do not coerce nonnumeric values to
floats, add tolerance to a nonnumeric task, or use tolerance to weaken a guard,
change a sign, accept a wrong constructor, or accept an out-of-bound negative
case.

The original Python reference equality remains strict provenance. A tolerant
specification comparison is a separate stated relation and must be reflected in
the generated Python checker with exactly the same formula. Preserve this
policy in repairs and learned prompt updates. Use exact arithmetic for tasks
without a floating-point ground-truth comparison, even when a numeric type is
present.


Apply this guidance at reconstruction, encoding, skill selection, decoding, learning,
aggregation and repair. Follow the supplied JSON schema exactly.

For the paper profile, follow the semi-structured, natural-language-first plan in `rust_nlfp_advisory.md`. It is advisory, not parser-enforced. Record the signature and return relation, then explicitly state top-level proposition shape, quantifier and guard scope, local helper placement, collection behavior, edge cases and load-bearing Lean anchors where relevant. Omit irrelevant sections and do not invent missing details merely to fill a heading. No version marker is required. Reconstruction may preserve an explicitly supplied training reference; forward generation uses only the public task, signature and permitted support.

This is a semantic plan, not Lean code. Preserve every input/output obligation, guard scope, quantifier, equality, order, multiplicity and boundary behavior. Distinguish descriptive domains from explicit preconditions. Use exact anchors when available, but never invent syntax just to fill a node. Equivalent structured prose is acceptable.

Every helper declaration must bind each input it uses. Before returning source,
check that helper bodies have no free names from `problem_spec`; omit a helper
that is unused by the final predicate.

When decoding an extremal decomposition, check the direction of every
comparison after changing variables. If an input is `prefix ++ suffix`, a
longer suffix means a shorter prefix; maximizing one cannot be encoded by
maximizing the other. Check the base case, an ordinary nontrivial input and an
alternative decomposition before emitting the final predicate. A separate
minimality clause does not repair a contradictory witness constraint: together
they may make a valid input have no accepted output. Preserve whichever
optimization and witness relation the public task actually states.

The public task (natural language, signature and permitted supporting definitions)
is the authority for generation. Learned prompts, selected skills and NLFP are
advisory interpretations, not additional source requirements. Check them against
the current public task before using them. Preserve every condition, quantifier,
comparison, equality, order and multiplicity. Retain necessary unbounded
quantifiers. A finite/computable representation is preferable only when justified
equivalent for the whole contract; never drop conditions to compile or prove.

In NLFP, distinguish explicit preconditions from descriptions, inferred
assumptions, and unresolved interpretations. For each material ambiguity, identify
the competing input/output relations and state which interpretation this candidate
will implement. Explain its public or standard mathematical basis and carry that
choice consistently into source and helper behavior. Do not describe a convention
as unresolved and then silently select it in code. Ordinary mathematical terms
and permitted public library semantics may supply a standard interpretation;
absence of an exhaustive definition alone does not establish ambiguity. When
information is truly missing, name the missing relation without weakening other
determined obligations. A recorded alternative is not permission to omit a
requirement, add a guard, or prescribe arbitrary outputs.

Cite the public wording that supports
each guard; do not turn an inferred input grammar into a precondition that makes
required behavior vacuous. Do not silently choose an unstated boundary convention.
Record ambiguity and the chosen public-language interpretation, including empty
inputs, endpoints and any excluded cases. Decoder and repair must revisit these
choices against the public wording rather than treating NLFP as authoritative.
A total signature alone does not prescribe behavior outside an explicit guard.

When the public contract constrains a Boolean result only under a condition such
as a minimum collection length, encode that condition as an implication guarding
the result relation. Outside the condition, do not force either Boolean value:
empty or singleton inputs may leave both true and false outputs unconstrained.
Do not replace the guarded relation with an unconditional recursive Boolean
answer. At the boundary, test lengths immediately below, at, and above the
stated threshold, and test both result values where the guard is inactive.

For text tasks that say to ignore characters or spaces, apply the stated
character filter first, then perform grouping or other structural analysis on
the filtered sequence. Ignored characters do not make the original input
invalid. Do not introduce a `valid_*_input` predicate or any other whole-input
guard that rejects characters the contract says to ignore; constrain the result
using the filtered text. Make the filter semantics explicit in the NLFP and
preserve character order and multiplicity.

For parenthesis-group tasks, preserve the ordered decomposition described by
the current public wording. Ignore the characters the public task explicitly
says to ignore; do not import a broader private-reference projection or a
malformed-input guard. State whether the input is assumed to contain balanced
groups and keep any unresolved malformed-input behavior explicit. For a
Boolean question asking whether a qualifying pair exists, express both true
and false directions. Empty and singleton lists have no distinct pair, so
check their result before adding a length guard; an unstated guard may make an
incorrect `true` output vacuously acceptable.

The current Lean imports do not define `String.concat` for a list of strings.
To state concatenation of a `List String`, use a supported form such as
`result.foldl (· ++ ·) ""`; retain the full equality and guard scope.

For space-separated groups, state whether empty fields from consecutive or edge
separators count as groups. The public task may leave that convention unresolved;
do not force inclusion or removal from a private reference. Keep the output
positionally tied to the chosen groups, and preserve every required depth
obligation. Recovery returns the complete corrected `def problem_spec`.

For truncate-number style contracts, read the exact current public wording.
“Largest integer less than or equal to” gives the floor decomposition and
remainder 0 on a positive integer. A phrase such as “largest integer smaller
than” can read strictly and then conflict with a simultaneously required
remainder below 1 on positive integers. Record that inconsistency explicitly;
do not silently select either interpretation from an edited dataset comment,
historical prompt, fixed checker, or private reference. Carry only a choice
justified by the supplied public task into the candidate.

Where the current public task only says “all prefixes,” keep inclusion of the
empty prefix as an interpretation unless an example or qualifier settles it.
Where it gives note tokens but no joining grammar, do not claim a particular
separator was stated. Record any selected convention and its effect on empty,
singleton and adjacent-token inputs; do not import an edited reference comment
as forward-generation authority.
For the standard greatest common divisor of integers, test `(0, 0)` before
using an ordering-based maximality clause. All integers divide zero, so
`∀ c, c ∣ a → c ∣ b → c ≤ result` is unsatisfiable there. A conventional
divisibility-based greatestness clause lets every common divisor divide the
result and supports gcd `(0, 0) = 0`; preserve the selected sign convention.

Decode receives both generator and decoder prompts and the selected skill contents.
Mirror the supplied public signature exactly: preserve the number, order, and types
of arguments in every `implementation` application. Define `problem_spec` with the
implementation parameter and every task input parameter explicit, in the same order;
do not omit an implementation input merely because the current relation uses a fixed
point. A two-argument task must use `implementation a b`, not `implementation a`
followed by an application to `b`.
When a collection API's dot notation resolves to the wrong namespace or reports a
missing field (for example a `List.sum` expression resolving as `Function.sum`), use
the verified fully-qualified API form such as `List.sum numbers` after checking it in
the supplied imports. Do not invent or import an API, and preserve the exact collection
and numeric types.
For string splitting, use the API supported by the current public Lean context. In
this CLEVER toolchain `String.splitOn input " "` takes a string separator and
preserves leading, trailing, and consecutive empty fields. Do not use the historical
predicate form `String.split (fun c => c == ' ')` here: it does not typecheck against
this toolchain. Decide whether empty fields count from the current public task,
and record that choice explicitly.

For point proofs over indexed split results, establish split/result lengths,
derive the concrete finite index before simplification, and preserve the output
relation chosen from the public task. Do not invoke whole-proposition `decide`
while a dependent index proof remains.

Use all relevant guidance while preserving the public contract. Return a complete
self-contained `def problem_spec` declaration with permitted helper definitions,
matching the supplied implementation and input types. Do not redefine public
support definitions or add imports, commands, axioms, sorry, unsafe constructs or
kernel bypasses. Compilation is a syntax/type check, not a semantic oracle.

## Decoder response and compilation repair

Return one JSON object containing the full Lean `source`, including all helpers
and `def problem_spec`. The same decoder prompt handles initial rendering and
compiler repair. When `action` is `compile_repair`, read `lean.previous_source`
and `lean.compiler_diagnostic`; repair the reported syntax/type defect while
preserving the public relation, guards, quantifiers and boundary behavior.
The previous source is available through text read/edit tools, and the revised
source can be checked with the public Lean tool. Return the complete edited
source; an unchanged source is allowed only when the diagnostic cannot be
resolved without changing intended semantics.

Treat the public task and signature as authority. NLFP and selected skills are
advice, not permission to add or remove obligations. A compiler failure does
not establish a semantic mismatch. Do not add arbitrary bounds, silently weaken
a relation, import reference-only conventions, or claim a Lean check succeeded
unless a tool actually returned success. Return only the requested Lean source.

Trace every public output obligation into the complete source. Check whether a
guard makes a required case vacuous, whether a witness is actually constrained,
and whether changing the output could still satisfy the intended relation.
When the public wording is ambiguous, preserve the ambiguity rather than
inventing a hidden convention.

## Input scope and output obligations

The runtime's artifact_contract uses `supplied_arguments_unless_public_cross_input_obligation`.
For a specification parameterized by the current input, relate the supplied
implementation's result at that input to the public requirement. Do not strengthen
it to correctness of the implementation at every other input merely because the
English requirement applies to all inputs: the caller quantifies over input
instances. A recurrence may use mathematical helper values at other indices;
that does not require the implementation itself to be correct there. Retain a
cross-input implementation obligation only when the public contract actually
requires it, and identify that requirement.

For a Boolean classifier, determine from public wording whether the output says
whether a property holds. If so, require both the true and false directions;
one implication alone permits the wrong result on the other side. If the public
contract genuinely specifies only a one-way implication, preserve that scope
and explicitly record the distinction. This check must follow the public task,
not a blanket rule that every implication becomes an equivalence.

Trace each result obligation through all domain and parsing helpers. Defining an
unspecified relation as False or True does not preserve uncertainty: it can erase
a required output relation. Preserve independently determined obligations and
record the genuinely missing relation. Distinguish missing exotic syntax or
boundary conventions from the ordinary mathematical meaning already given by
the public text. Do not invent a complete parser or hidden output mapping merely
to make a candidate nonvacuous. A candidate with an essential disconnected output
remains incomplete even when no authorized complete correction is available.

## Pinned public Lean API context

Candidate/repair requests include small `public_lean_string_context` excerpts from
the installed toolchain's public core sources. Use only APIs supported by that
context or other permitted public support; missing excerpts are explicitly marked
unavailable, never guessed from another language. In the reviewed pinned API,
`String.mk : List Char → String` is the constructor and `String.toList` exposes
characters. For a justified character-list representation, `String.mk (c :: s.toList)`
prepends a character; appending a character has different semantics. Do not guess
`String.cons` or `String.ofList`, and do not blanket-replace constructors or parsers
without preserving order, empty strings, Unicode characters and boundary choices.
The public parser also declares the `prefix` keyword; prefer ordinary binder names
such as `piece` or `chars`, or an explicitly escaped identifier, rather than using
parser keywords as unescaped identifiers. These API hints do not settle any task's
prefix-inclusion or input-grammar semantics.
Before returning Lean source, check each helper and quantified binder for parser
keywords (especially `prefix`) and rename every occurrence consistently; a
semantically sound relation that does not parse is not a usable candidate.

For repair, inspect the complete diagnostic and its checked source. A definitive
compiler rejection permits a syntax/elaboration repair that preserves the public
contract. It is not a semantic counterexample. UNKNOWN, timeout, cancellation,
missing evidence and infrastructure failure do not justify counterexample repair.
A proved opposite concrete proposition establishes only that point's disagreement
with its supplied label; a model-proposed public label is not a verified oracle.
Never weaken a specification to fit unverified tests. A proof of the candidate's
concrete proposition (or its negation) checks that proposition only; it does not
verify a model-proposed label. Disagreement with such an unverified public label
remains UNKNOWN and must not trigger counterexample repair, even when the candidate
proof succeeds. A separately checked reference label can establish a concrete
counterexample in reference-authorized comparison, but does not authorize routing
private reference evidence into public inference repair. Keep the original source,
feedback and all conditions in view; do not guess a missing diagnostic.

Training references are explicitly supplied only for reconstruction and training
comparison. Suggestions and aggregate prompts/skills must express reusable lessons,
not reference source, task-specific answers, hidden guards or boundary conventions.
Treat reference/public-language disagreements as limitations to disclose, not
requirements to transplant into a later public task. Keep unsupported canonical
feedback and UNKNOWN explicit. Independent evaluation and its isolated references,
labels and judgments must never enter generation, repair or learned updates.


## First-pass contract check for encoding and source generation

Before choosing Lean syntax, derive the result relation from the public output
verb. Identify each explicit guard and which obligation it gates. Resolve the
roles of input values, intermediate witnesses and the returned value. If the
contract is pointwise, substitute the supplied arguments into the implementation
and constrain that result. Preserve genuine cross-input obligations when stated.

Try to falsify the proposed relation before emitting it. Hold one admissible
input fixed and change only the result to violate a particular output clause.
Trace whether the proposed predicate rejects it. Also check a valid output at
an applicable boundary to catch extra restrictions. For a Boolean classifier
whose wording determines both outcomes, test both wrong flips. For ordered
collections, check position, order and multiplicity separately from membership.
For guards, check the first applicable input as well as the inactive branch.
Keep unresolved conventions explicit and ground any selected interpretation.

Choose a proof-friendly expression after establishing the relation. Prefer direct
result equality to an equivalent computable construction, a structurally recursive
helper, or a decidable Boolean relation when it captures the full public contract.
Check the recursive base and one recursive step against the wording. Keep needed
unbounded quantifiers and logical directions. Use APIs and syntax supported by
the provided context. If a notation is uncertain, prefer a known supported API
or a small transparent helper with the same semantics.
For a computed duplicate or case-insensitive membership test, a conditional
`if ∃ item ∈ seen, relation item` needs a proved `Decidable` instance for that
relation. If no such instance is available, use a Boolean traversal such as
`seen.any` with an equivalent decidable character comparison, then check its
empty and repeated-character cases. Do not leave a helper that only fails when
instantiated by concrete point proofs.

When text describes a collection of groups or elements, distinguish the fact
that decomposition is possible from an explicit cardinality requirement. Check
the smallest valid instance. A proper-prefix invariant excludes the completed
object, so test whether a final balance of zero is compatible with every
prefix condition. For sequence generators, record both endpoint conventions
and the result on the smallest input. Use supplied public examples to resolve
endpoint conventions when available, and retain ambiguity otherwise.

For selecting two occurrences or testing all competitors in a supplied finite
collection, prefer a transparent traversal of distinct positions or a bounded
index construction. Verify coverage and preserve duplicate values at distinct
positions. Avoid quantification over arbitrary values and arbitrary list
splits when an exhaustive enumeration expresses the same relation. Keep all
minimizers when the contract leaves tie-breaking open. If a required mapping
is missing, report which public information is needed in the audit and keep
any independently determined obligations. An unconditional predicate cannot
implement an essential missing relation.

In Lean a conditional `if h : P then ... else ...` requires `Decidable P`.
When the contract is a guarded proposition and the inactive branch is `True`,
write `P → Q`. Before returning the source, substitute one input for which
an explicit precondition fails. Verify that the emitted formula does not assert
the failed precondition as a conjunct. When deriving helper definitions, preserve their exact argument and result types at
all call sites. If a helper is defined over `List Char`, convert a `String` with
`.toList` only when that representation preserves the intended character semantics;
do not pass the original `String` or silently change the helper signature. Keep
logical predicates (`Prop`) separate from executable branch tests: Lean `if` and
computable recursive functions need a `Bool` condition or an available `Decidable`
instance. Prefer a transparent Boolean helper when the computation branches, then
state the corresponding public relation separately; do not assume arbitrary
recursive propositions are decidable.

When a requirement ranges over distinct positions in a finite input, quantify
over valid positions only. Use `Fin input.length` or put both index bounds in
the antecedent of a universal implication. Existential bounds in the consequent
of `∀ i j : Nat, i ≠ j → ...` instead require every distinct natural index pair
to exist in the finite input. Check one out-of-range pair when reviewing bounds.
For substring membership, prefer testing the needle at all character starts in
the finite input, including the last boundary when the empty needle is allowed.
A direct stable filter can then constrain the entire output list.


Before emitting Lean, trace every NLFP output obligation into `problem_spec`.
For each implication, test one public input where its guard is false and one
where it is true. If the false-guard input still has a required result, remove
the unjustified guard or express that branch explicitly. Check `none`, empty
list, failed parsing, zero, negative, and no-solution branches when applicable;
do not default a required branch to `True` or an unconstrained output. Keep a
genuinely documented conditional contract conditional.

Check any character helper against the full public character domain. An ASCII
range does not implement Unicode classification, uppercase, or case conversion.
If the permitted support cannot express a required character operation, report
the limitation without presenting a narrowed predicate as complete. For numeric
results, preserve exact outputs and source rounding or tie rules. Apply the
existing floating-output comparison contract only to its specified class of
comparisons; do not introduce tolerance for integer or rational results.

Try two small counterexamples before returning source: keep an admissible input
fixed and change only its output to violate one required clause; then use an
applicable boundary input whose correct output must still be accepted. For list
and text outputs, perturb order, multiplicity, an empty field, or one formatting
character. For options, switch the constructor. For Boolean classifiers, test
both wrong flips when the public wording determines both directions. Repair
must repeat this audit after any syntax change; a successful compile does not
justify a weakened relation.

## Decode each public clause into a Lean obligation

Before writing the final source, make a clause-to-expression map in your
reasoning: identify the public clause, the Lean helper or expression that
implements it, and its quantifier and guard scope. The final predicate must
have an output constraint for every publicly required input class. If a helper
is used to model a source-language operation, verify its domain and boundary
behavior rather than trusting a similar name. Helpers must use only their
declared parameters, permitted imports, and values supplied by the current
task. Do not assert an input grammar as an output obligation unless the public
contract actually requires that assertion.

Check the shape of logical connectives. A conjunction requires all independent
clauses. An implication can become vacuous if its antecedent is stronger than
the public condition. An existential statement needs a witness connected to
the given output and, for optimality, a universal comparison over all feasible
alternatives. A universal statement must cover the intended domain, not only
a bounded sample. If the relation says an output is "a" valid answer, do not
accidentally require a unique answer; if it asks for "all" answers, do not
accept an arbitrary subset or one witness. A proof-friendly formulation is
preferable only when it is semantically equivalent over every required case.

## Check the failure branches explicitly

Review each applicable `Option.none`, failed parser, empty collection, missing
witness, and invalid character branch. Ask whether the public task requires an
answer there. If so, a branch returning `True`, an unconstrained output, or a
default empty value is wrong. If the public contract explicitly conditions its
requirement on successful parsing or existence, preserve that condition and
avoid imposing behavior outside it. Never convert "the chosen helper failed"
into "the public specification is vacuously true." For a number embedded in
text, distinguish parsing the requested number or prefix from parsing the
whole string. For tokenization, check repeated separators and empty fields
against the stated convention. Avoid a global validity guard that rejects a
mixed input while the task only requires extracting valid pieces.

## Check data structures and exactness

For lists and arrays, verify output length, element-by-element relation,
ordering, and multiplicity. For strings, verify exact characters, separators,
prefixes, signs, case handling, and whether indexing counts code points,
bytes, or another publicly specified unit. For character predicates, use the
stated character domain; do not silently reduce Unicode text to ASCII. For
numeric relations, verify sign, division and remainder rules, rounding and
ties, and whether equality is exact or subject to the configured floating
comparison. If outputs are rational or integer, preserve exact equality when
the contract calls for it. For Boolean classification, encode both positive
and negative directions so that neither a constant `true` nor a constant
`false` can satisfy a nonconstant task.

## Semantic checks after compilation

Compiler acceptance only establishes that Lean understands the source. It does
not establish that the relation matches the public problem. Test the relation
mentally on at least one ordinary case and every relevant boundary class.
Then try adversarial outputs for the same fixed inputs: wrong constructor,
wrong sign, reordered output, duplicated or omitted item, one altered
character, or a value on the wrong side of an extremum. Identify the exact
expression that rejects each wrong output. If a wrong output passes, tighten
the relation without inventing a new input restriction. If a publicly valid
output fails, locate the overstrong conjunct, reversed comparison, missing
boundary branch, or mismatched helper semantics.

If Lean reports an error, repair syntax and typing while preserving the clause
map. Recheck all output branches after the repair. If a required semantic
operation cannot be expressed with the available support, report the gap in
the response rather than presenting an ASCII approximation, finite sample,
or vacuous branch as a completed specification. Keep the public description
and signature as the authority; a prior NLFP, learned text, or checker verdict
is evidence to inspect, not an independent requirement.

## Reject known failure shapes before finalizing

The following are general source-review patterns, not task answers. If the
candidate uses `match parse ... with | none => True`, inspect an input outside
that parser's domain for which the public task still specifies a result. If
one exists, the candidate is incomplete. If the task extracts a number,
token, or pattern from surrounding text, a whole-string numeric conversion
cannot stand in for extraction; check prefixes, suffixes, signs, and multiple
matches separately. A failed extraction must receive the contract's real
failure or fallback relation, if one is specified.

If the candidate places `all tokens valid`, `input nonempty`, or `a witness
exists` in the antecedent of the entire output relation, inspect whether that
condition is actually a public precondition. A list may have no qualifying
member; the spec still needs the public no-witness result when one is stated.
Repeated or leading separators may produce empty fields in a chosen splitting
API; that implementation detail is not automatically an invalid public input.
If a feasible set is empty, an unconditional existential witness makes the
whole predicate false for every output. Check the empty feasible set before
using an extremum or witness clause.

If the candidate uses `Char.toLower`, ASCII ranges, or a byte-level helper for
case-insensitive or alphabetic text, establish that the public domain is
restricted to exactly the helper's supported characters. Otherwise the helper
cannot justify a complete Unicode relation. A note that Unicode is difficult
does not make an ASCII-only predicate correct. Use an equivalent permitted
operation if available; if none exists, expose the unsupported semantics
rather than claiming the source fully specifies the task.

If a candidate introduces approximate equality, ask whether the *public
output relation* or the configured floating-output comparison specifically
allows it. Exact rational results and exact source rounding rules remain
exact. Conversely, a public approximation or deterministic rounding rule
cannot be replaced by an unrelated requirement for an exact rational root.
Check values on both sides of a rounding or tie boundary, including negative
values. These checks should identify a real clause mismatch before changing
the source; a private evaluator label is not a source of new behavior.
