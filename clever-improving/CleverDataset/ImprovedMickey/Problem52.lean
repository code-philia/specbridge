import CleverImports

/-
Function: def below_threshold(numbers: List[Int], threshold: Int) -> bool

Return True exactly when every number is strictly less than threshold.
An empty list returns True.

Public examples
below_threshold([1, 2, 4, 10], 100) → True
below_threshold([1, 20, 4, 10], 5) → False
-/

namespace P052

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int)
    (threshold : Int) : Prop :=
  -- spec
  let numbers_below_threshold :=
    ∀ i, i < numbers.length → numbers[i]! < threshold;
  -- input condition
  True

def postcondition
    (numbers : List Int)
    (threshold : Int)
    (h_pre : precondition numbers threshold)
    (implementation :
      (numbers : List Int) →
      (threshold : Int) →
      (h_pre : precondition numbers threshold) →
      Bool)
    (result : Bool) : Prop :=
  -- spec
  let numbers_below_threshold :=
    ∀ i, i < numbers.length → numbers[i]! < threshold;
  -- input condition
  result ↔ numbers_below_threshold

def problem_spec
    (implementation : List Int → Int → Bool)
    (numbers : List Int)
    (threshold : Int) : Prop :=
  ∀ h_pre : precondition numbers threshold,
    postcondition numbers threshold h_pre
      (fun numbers threshold _ => implementation numbers threshold)
      (implementation numbers threshold)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Int) (threshold: Int) : Bool :=
decide (∀ i, i < numbers.length → numbers[i]! < threshold)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Int)
(threshold: Int)
: Spec.problem_spec Impl.implementation numbers threshold  :=
by
  intro h_pre
  simp [Spec.postcondition, Impl.implementation]

end Proof

end P052
