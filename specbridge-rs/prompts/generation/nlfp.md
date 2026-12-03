# Numeric output tolerance

When a floating-point candidate output is compared with a
floating-point ground-truth output, record and carry the configured relation into the Lean
specification and Python checker. It is part of the evaluation contract even
when the source language's floating-point spelling differs from Lean's numeric
representation:

```text
error_bound = max(1e-6, 1e-6 * abs(ground_truth))
abs(candidate - ground_truth) <= error_bound
```

Use the absolute ground-truth value for the relative term. Apply the rule
recursively to floating-point leaves in structured values while preserving shape,
length, ordering, keys, constructors, and all nonnumeric obligations. Use strict equality for tasks without a floating-point ground-truth comparison.
Do not invent a tolerance for nonnumeric tasks or use it to weaken guards or
negative cases.


Write one Natural-Language Formalization Plan (NLFP) for the current public
requirement and its supplied Lean signature. The paper defines five modules:
Signature, Definitions, Relation, Boundaries, and Scaffold. Keep this order.
Signature and Relation are required. Include the other modules when their
content is needed. Use plain natural language for claims, with exact Lean
names or operators only where type, scope, or meaning depends on them.

```text
Signature:
Input <name> : <exact Lean type> -- <role>        (repeat for each input)
Result <name> : <exact Lean type> -- <role>

Definitions:                                    (when needed)
Define <semantic object> as <meaning> using <permitted Lean anchor>

Relation:
[soundness | coverage | multiplicity | order | alignment | case | recursion]
  Assuming <guard, if publicly stated>, for every/there exists <typed witness>,
  <precise claim connecting the implementation result to the input>.

Boundaries:                                     (when needed)
[edge] <publicly determined boundary behavior>
[forbidden] <nearby rewrite that changes this task's semantics>
[ambiguous] <competing public readings and chosen justified reading>

Scaffold:                                      (when needed)
Use/Avoid <Lean helper or operator> for <specific type or semantic reason>
```

A module can contain several lines. In Relation, list every independent
obligation, including the result constructor, witness connection, complete
membership or count conditions, position and order constraints, and each
branch's guard. State the top-level logical shape: equality, conjunction,
implication, biconditional, existential, universal, `if`, or `match` when it
changes acceptance. Distinguish the guard on one clause from a guard on the
whole relation. In Definitions, record helper types, scope, and whether a
local let occurs before or inside a branch, binder, or connective. In
Boundaries, include the relevant empty, singleton, tie, failed parse,
no-witness, zero, negative, separator, and character-domain cases. In
Scaffold, mention only anchors supported by the current Lean context.

The NLFP is advisory text for the decoder, not a parser schema or a Lean dump.
The public task and supplied signature are authority; a pattern remembered
from another CLEVER task can suggest a check but cannot add a requirement.

Preserve the complete relation and the scope of its clauses. For a decomposition,
state what the pieces concatenate to and how the result uses each piece; for a
recursive relation, state the base case and the exact recursive input. Before
returning the plan, mentally trace an ordinary case and the relevant empty,
singleton, tie, invalid-input or boundary cases. A plan that says only what an
algorithm computes is insufficient if the requested specification is a relation
with witnesses, guards or multiple allowed outputs.

Before returning, compare each acceptance-critical qualifier in the plan with
the current public wording: strict versus non-strict comparisons, `nonempty`
versus all elements, exact token separators and whitespace, included endpoints,
and explicit empty-input behavior. Quote the decisive public phrase in the
relevant clause when a common convention could reverse it. Do not replace an
explicit public qualifier with a generic convention inferred from a task name.
If the phrase itself does not decide whether an endpoint is included, whether
an empty item belongs to a collection, or how adjacent tokens are separated,
mark that choice as an interpretation. A generic word such as “all” does not
by itself settle the empty-prefix convention, and a token legend does not
specify a delimiter. Never claim those choices were explicitly stated.
For greatest-common-divisor style relations, inspect the both-zero input: a
universal numerical maximum of common divisors is not available there, while
the conventional gcd can be zero. If selecting the conventional gcd, express
greatestness through divisibility of the result by every common divisor (with
the chosen sign convention), not an unbounded numerical `c ≤ result` clause.
State how the selected relation handles the both-zero input.

The source of authority depends on the stage. In reconstruction, an explicitly
supplied training reference and its permitted context determine the exact
acceptance relation, including weak or awkward clauses; record its load-bearing
connectives, helper placement and operator anchors. In forward generation, only
the public task, signature, permitted support and accepted public feedback may
justify clauses. Do not infer a hidden benchmark skeleton, private reference
condition, canonical-program behavior or fixed-test label. When public wording
is ambiguous, state the competing interpretations and the selected publicly
justified interpretation, or mark the decision unresolved. Do not turn an
unresolved choice into a silent assertion or guard.


For the current public task, list each stated input restriction and the output
relation on every remaining input class. Distinguish a documented precondition
from a description of typical input. In the NLFP, name the condition guarding
each output clause and explain what happens when it is false. A total public
requirement must not acquire a parsing, nonempty, positivity, or solvability
guard. Where the public text genuinely leaves a case unspecified, say so;
never turn uncertainty into `True`, `none => True`, or an empty-list escape
for an otherwise required result.

Record applicable source-language operations before translating them: character
case and classification over the stated character domain, signed remainder,
rounding and ties, digit prefixes and signs, token splitting and empty fields,
stable ordering, duplicate values, and exact output formatting. Use only public
wording, examples, and permitted support to choose these semantics in forward
generation. A Python-style term in the public task does not license an ASCII
approximation of a Unicode operation. If a required relation cannot be stated
with the permitted Lean support, mark that gap explicitly instead of silently
narrowing the domain.

Include a compact boundary table in the NLFP for applicable cases: empty,
singleton, zero, negative, equal or descending inputs, repeated separators,
no-solution or failed-parse branch, and one non-ASCII character. State the
expected relation only when the public contract determines it; otherwise mark
the interpretation. Check that changing only the output to an invalid value
would make the proposed relation false on each required branch.

## Build a public contract inventory

Read the public description, signature, and permitted definitions as one
contract. For every clause, record its input domain, output obligation,
quantifier scope, and the public phrase that supports it. Separate facts about
the input from facts the output must satisfy. A phrase such as "for each item"
usually asks for a relation for every item, while "if an item exists" may be
a genuine condition. Do not turn ordinary examples or common input patterns
into an unstated precondition. Check whether the output is required to be
unique, one valid witness, all witnesses, a count, an optimum, or a decision.
Those are different specifications even when they agree on small examples.

For a collection result, track exact length, positional correspondence,
ordering, duplicates, and the empty case independently. For an option or
Boolean result, write both constructor or truth-value branches when public
wording determines them. For an extremum, specify the feasible set, witness
membership, comparison direction, ties, and the no-witness case. For a parser,
specify which text is consumed, which prefixes or suffixes may remain, and
whether failure is an actual output branch. If a task has several clauses,
their conjunction must remain visible in the NLFP; success on one clause does
not compensate for losing another.

## Branch and vacuity audit

Make a compact case split over the meaningful input classes. Include any
applicable boundary such as zero, negative, empty, singleton, repeated value,
missing witness, invalid character, leading or trailing separator, and
multiple equivalent optima. Mark each class as publicly determined or
genuinely underdetermined. When a guard is proposed, find one admissible input
inside it and one outside it. Ask whether the latter still has a required
output. If yes, the guard is too strong. A relation that becomes `True` after
`none`, failed parsing, or an empty list is acceptable only when the public
contract explicitly leaves that branch unconstrained. Do not use failure of a
chosen implementation strategy to define the public input domain.

For each required branch, imagine keeping the input fixed and replacing the
output with an obviously wrong value of the same type. The planned relation
must reject that value. For a Boolean predicate, check both false-positive and
false-negative directions. For an existential output, ensure the witness is
connected to the supplied output, and that an unconstrained witness cannot
make every output pass. For a universal condition, do not replace all cases by
a handful of examples or an arbitrary finite bound.

## Translation details that affect semantics

Identify source-language operations named or implied by the public task before
choosing Lean helpers. Check integer division and signed remainder, floors and
rounding, equality versus approximate comparison, string indexing units,
Unicode-aware case or classification, tokenization with repeated separators,
and exact formatting. Preserve input and output types: a `Rat` relation is not
automatically a floating-point comparison, and an integer task remains exact.
If a finite/computable Lean form is available, explain why it is equivalent on
the whole stated domain; otherwise keep the necessary quantified relation.
Never silently replace a difficult operation by ASCII ranges, sample points,
or a smaller domain merely because that form is easier to compile or prove.

The NLFP should be concise enough to guide generation yet complete enough to
reconstruct every public obligation. End with a short audit listing clauses,
boundary branches, unresolved interpretation choices, and any required helper
semantics. This is guidance for the current public task, not an invitation to
import training examples, hidden references, or evaluator decisions.

When a task describes finding a numeric fragment inside text, record the
fragment grammar and surrounding-text policy separately. A whole-input parser
may fail even when the required fragment exists. When a task asks for a result
derived from a selected member of a collection, include both the selected
member relation and the no-member branch. For text normalization, name the
character domain that the public wording actually covers; do not assume a
Lean `Char` helper is Unicode-equivalent merely from its name.

## CLEVER Improved public-description playbook

This profile is intended for the bundled CLEVER Improved tasks. Apply each
item only when the current public description and signature call for it. The
current task's wording takes precedence over these examples. Many Improved
descriptions deliberately sharpen an older task: a declared input grammar,
ASCII-only behavior, no-solution scope, rational approximation, or exact
format is part of the current public contract. Do not import a broader rule
from a similar task or from an evaluator's disagreement.

1. Copy explicit domain restrictions into the NLFP as restrictions, and
   distinguish them from an output clause. Examples of public restrictions in
   this dataset include nonempty lists, equal-length bit strings, positive
   endpoints, valid number words, a fixed token grammar, and bounded bases.
   A restriction stated in the task may justify a conditional relation or
   precondition; an unstated restriction added for convenience may not.

2. For strings, record the exact unit of splitting: literal space, arbitrary
   whitespace, comma or space, sentence delimiter, or token grammar. Record
   whether empty fields are kept, ignored, or impossible under the stated
   domain. If words are returned or rejoined, record their original order,
   multiplicity, and separator style. If a string result is a binary numeral,
   state whether a `0b` prefix is required; do not infer one from the type.

3. For character rules, record whether the task says ASCII letters, ASCII
   uppercase only, English vowels, or unrestricted Unicode characters.
   Folding ASCII uppercase while leaving every other character unchanged is
   a different relation from Unicode case folding. A rule about the final
   character, the first token of a sentence, or a vowel between consonants
   needs the precise position and neighboring-character conditions.

4. For number formatting, record decimal sign handling, leading zeroes,
   digit contribution, base prefix, and the representation of zero. The length
   of a negative decimal representation includes a minus sign when the task
   says so. Least non-negative remainder modulo ten is not the same as a
   negative remainder. Half-up, half-away-from-zero, and source default
   rounding have different tie behavior; name the stated one.

5. For order and selection, record whether the source asks for ascending or
   descending order, stable order among ties, original index as a tie-breaker,
   lexicographic minimum, or preservation of input order. If an output is a
   path or sequence, distinguish the values at positions from the existence
   of a path with those values. For a nested list, preserve row and column
   indices as well as whether rows can have unequal lengths.

6. For arithmetic, record exact versus approximate targets. A task may allow
   a rational point whose polynomial residual is within a public tolerance,
   or a rational area whose square is close to the stated square; neither
   requires an exact rational root. Conversely, a simple rational mean or
   median need not acquire an extra numeric tolerance. A special-case output
   such as a sentinel for an invalid triangle is part of the output relation.

7. For recursion and finite search, record base cases, recurrence indices,
   inclusion of endpoints, and any defined behavior at zero. If a mathematical
   sequence depends on an open existence claim, do not silently assert a
   total computable answer for every input. Preserve the public limitation
   in the plan, then choose only a justified relation for the current task.

8. For expression evaluators, record operator precedence, associativity,
   left-to-right evaluation within a level, and exceptional operations such
   as a specified zero-divisor convention. A left fold over all operators is
   wrong when exponentiation or multiplication has higher precedence. The
   length relation between operators and operands is a separate input
   condition, not permission to omit value semantics.

Use public examples as consistency checks for the *stated* branches. They do
not exhaust the function and should not be copied as a lookup table. End the
NLFP with a branch matrix covering the applicable cases and a short list of
the exact choices that the decoder must preserve.
