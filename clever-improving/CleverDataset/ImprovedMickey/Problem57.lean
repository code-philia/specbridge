import CleverImports

/-
Function: def monotonic(numbers: List[int]) -> Bool

Return True if the list is nondecreasing or nonincreasing. Equal adjacent
values are allowed in either direction.

Public examples
monotonic([1, 2, 4, 20]) → True
monotonic([1, 20, 4, 10]) → False
monotonic([4, 1, 0, -10]) → True
-/

namespace P057

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  let non_ordered := ∃ i j,
    i < numbers.length - 1 ∧
    j < numbers.length - 1 ∧
    (numbers[i]! < numbers[i+1]!) ∧
    (numbers[j+1]! < numbers[j]!);
  -- input condition
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      Bool)
    (result : Bool) : Prop :=
  let non_ordered := ∃ i j,
    i < numbers.length - 1 ∧
    j < numbers.length - 1 ∧
    (numbers[i]! < numbers[i+1]!) ∧
    (numbers[j+1]! < numbers[j]!);
  -- input condition
  result ↔ ¬non_ordered

def problem_spec
    (implementation : List Int → Bool)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
noncomputable def implementation (numbers: List Int) : Bool :=
by
  classical
  exact
decide (¬ ∃ i j,
  i < numbers.length - 1 ∧
  j < numbers.length - 1 ∧
  (numbers[i]! < numbers[i+1]!) ∧
  (numbers[j+1]! < numbers[j]!))

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Int)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  classical
  simp [Spec.postcondition, Impl.implementation]

end Proof

end P057
