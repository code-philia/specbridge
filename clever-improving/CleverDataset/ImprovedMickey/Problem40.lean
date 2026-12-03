import CleverImports

/-
Function: def triples_sum_to_zero(numbers: List[int]) -> Bool

Return True if three entries at distinct indices sum to zero. Equal values at
different indices may be used together. Otherwise return False.

Public examples
triples_sum_to_zero([1, 3, 5, 0]) → False
triples_sum_to_zero([1, 3, -2, 1]) → True
-/

namespace P040

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  -- no input restriction
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      Bool)
    (result : Bool) : Prop :=
  let sum_i_j_k (i j k : Nat) : Prop :=
    numbers[i]! + numbers[j]! + numbers[k]! = 0
  let exists_zero :=
    3 ≤ numbers.length ∧
    ∃ i j k,
      i ≠ j ∧
      i ≠ k ∧
      j ≠ k ∧
      i < numbers.length ∧
      j < numbers.length ∧
      k < numbers.length ∧
      sum_i_j_k i j k
  -- result should indicate whether such three elements exist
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
    (3 ≤ numbers.length ∧
      ∃ i j k,
        i ≠ j ∧
        i ≠ k ∧
        j ≠ k ∧
        i < numbers.length ∧
        j < numbers.length ∧
        k < numbers.length ∧
        numbers[i]! + numbers[j]! + numbers[k]! = 0)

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

end P040
