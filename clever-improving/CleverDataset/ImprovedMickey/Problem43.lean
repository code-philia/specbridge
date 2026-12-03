import CleverImports

/-
Function: def pairs_sum_to_zero(numbers: List[int]) -> Bool

Return True if two entries at distinct indices sum to zero. Equal values at
different indices may be used together. Otherwise return False.

Public examples
pairs_sum_to_zero([1, 3, 5, 0]) → False
pairs_sum_to_zero([1, 3, -2, 1]) → False
pairs_sum_to_zero([1]) → False
pairs_sum_to_zero([2, 4, -5, 3, 5, 7]) → True
-/

namespace P043

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  let sum_i_j (i j: Nat) : Bool :=
    numbers[i]! + numbers[j]! = 0;
  let exists_zero := 2 ≤ numbers.length ∧ (∃ i j, i ≠ j ∧
   i < numbers.length ∧ j < numbers.length ∧
   sum_i_j i j)
  -- spec
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      Bool)
    (result : Bool) : Prop :=
  let sum_i_j (i j: Nat) : Bool :=
    numbers[i]! + numbers[j]! = 0;
  let exists_zero := 2 ≤ numbers.length ∧ (∃ i j, i ≠ j ∧
   i < numbers.length ∧ j < numbers.length ∧
   sum_i_j i j)
  -- spec
  result ↔ exists_zero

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
  exact decide
    (2 ≤ numbers.length ∧
      ∃ i j,
        i ≠ j ∧
        i < numbers.length ∧
        j < numbers.length ∧
        numbers[i]! + numbers[j]! = 0)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers : List Int)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  classical
  simp [Spec.postcondition, Impl.implementation]

end Proof

end P043
