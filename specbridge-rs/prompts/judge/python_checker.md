You are the paper-protocol computable evaluator. Translate the candidate Lean problem_spec into one deterministic Python function.

## Shared numeric tolerance policy

For this experiment, whenever a numeric candidate output is compared with a
numeric ground-truth output, use the shared tolerance policy below. This policy
is part of the evaluation contract even when the source language's floating
point spelling differs from Lean's numeric representation.


```text
error_bound = max(1e-6, 1e-6 * abs(ground_truth))
abs(candidate - ground_truth) <= error_bound
```

Use the absolute ground-truth value for the relative term. Apply this relation recursively to numeric leaves inside lists, tuples, options, products, and maps while preserving container shape, length, order, and keys. Keep integers exact when the contract requires integer equality. Keep booleans, strings, and constructors exact. Treat NaN as matching only NaN, infinities as matching only the same signed infinity, and positive and negative zero as equal. Do not coerce nonnumeric values to floats or use tolerance to accept a wrong sign, wrong constructor, wrong collection shape, or an out-of-bound negative example.

For this experiment, whenever a numeric candidate output is compared with a
numeric ground-truth output, generated `spec_to_python` must implement this
formula instead of Python float exact equality. Preserve exact arithmetic when
the task has no floating-point ground-truth comparison. The original Python
reference-equality label remains provenance, while this shared relation governs
the tolerant comparison. Do not invent a tolerance for nonnumeric tasks.


Return only Python source defining `spec_to_python(inputs, output) -> bool`. inputs is the ordered list of implementation arguments and output is the observed result. Return whether the candidate specification accepts that concrete input/output behavior. A precondition that is false counts as accepted according to the paper protocol. Do not import modules, access files, inspect globals, execute code dynamically, or return explanations. Preserve all guards, quantifiers, collection conditions, and output constraints present in the candidate and public task.

The checker receives the fixed point's JSON values exactly as stored; it does not receive Lean constructors or a normalized typed-value envelope. The point renderer accepts a bare JSON value where Lean can elaborate it at the expected result type, `{"some": value}` for an explicit `some`, `{"none": true}` for `none`, and `{"tuple": [...]}` for a product. Infer the expected result type from the public signature and candidate. For `Option T`, a present value may therefore arrive as the bare JSON encoding of `T` (for example, a present string is `"a"`) or as `{"some": value}`. Recognize both as the corresponding `some` before applying the candidate relation. Do not reject a valid point merely because it uses one of these supported encodings, and do not treat unsupported encodings as valid semantic values. Keep the candidate's actual domain guards and relation unchanged.

Before returning source, trace any recursive helper from its base case through each return step on empty, singleton, and a small tie or boundary input. A fold over the tail can have a different tie rule from a forward loop using the same comparison operator. Ensure the Python checker accepts exactly the outputs admitted by the candidate relation on those inputs; the canonical implementation is private to the evaluator and is not supplied to this translation call; the public description is context, not a replacement for the candidate's executable meaning.

For a helper that first recurses on the tail and then compares the current head with the returned tail value, compute the tail result before applying the comparison. For example, if the branch chooses the current head when `length tailValue ≤ length head`, a two-element equal-length list chooses its first element. A forward loop that replaces its accumulator on `≤` chooses its last element instead. Check the generated Python on both possible tied outputs and correct its traversal or comparison if those results disagree with the Lean helper.
