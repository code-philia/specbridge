import CleverImports

/-
Function: def specialFilter(nums: List[int]) -> int

Write a function that takes an array of numbers as input and returns
the number of elements in the array that are greater than 10 and both
first and last digits of a number are odd (1, 3, 5, 7, 9).
-/

namespace P146

namespace Spec

-- Ground-truth specification

def precondition
    (nums : List Int) : Prop :=
  True

def postcondition
    (nums : List Int)
    (h_pre : precondition nums)
    (implementation :
      (nums : List Int) →
      (h_pre : precondition nums) →
      Int)
    (result : Int) : Prop :=
  result = Int.ofNat
      ((nums.filter fun n =>
        decide (
          n > 10 ∧
          Odd ((toString (Int.natAbs n)).toList[0]!.toNat - Char.toNat '0') ∧
          Odd (n % 10))).length)

def problem_spec
    (implementation : List Int → Int)
    (nums : List Int) : Prop :=
  ∀ h_pre : precondition nums,
    postcondition nums h_pre
      (fun nums _ => implementation nums)
      (implementation nums)

end Spec

namespace Impl

def implementation (nums : List Int) : Int :=
  Int.ofNat (nums.filter (fun (n : Int) => decide (n > 10 ∧
    Odd ((toString n.natAbs).toList[0]!.toNat - Char.toNat '0') ∧ Odd (n % 10)))).length

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(nums: List Int)
: Spec.problem_spec Impl.implementation nums := by
  intro _
  rfl

end Proof

end P146
