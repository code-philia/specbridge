import CleverImports

/-
Function: def order_by_points(nums: List[int]) -> List[int]

Write a function which sorts the given list of integers
in ascending order according to the sum of their decimal digits.
For a negative number, only its most significant digit contributes
negatively. The remaining digits contribute positively.
Note: if there are several items with similar sum of their digits,
order them based on their index in original list.
-/

namespace P145

def digit_sum (n : Int) : Int :=
  _root_.digit_sum n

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
      List Int)
    (result : List Int) : Prop :=
  ∃ indices : List Nat,
    (List.range nums.length).Perm indices ∧
    indices.Pairwise (fun i j =>
      digit_sum nums[i]! < digit_sum nums[j]! ∨
      (digit_sum nums[i]! = digit_sum nums[j]! ∧ i ≤ j)) ∧
    result = indices.map (fun i => nums[i]!)

def problem_spec
    (implementation : List Int → List Int)
    (nums : List Int) : Prop :=
  ∀ h_pre : precondition nums,
    postcondition nums h_pre
      (fun nums _ => implementation nums)
      (implementation nums)

end Spec

namespace Impl

-- Ground-truth implementation
def indexLE (nums : List Int) (i j : Nat) : Bool :=
  decide (digit_sum nums[i]! < digit_sum nums[j]! ∨
    (digit_sum nums[i]! = digit_sum nums[j]! ∧ i ≤ j))

def implementation (nums : List Int) : List Int :=
  ((List.range nums.length).mergeSort (indexLE nums)).map (fun i => nums[i]!)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(nums: List Int)
: Spec.problem_spec Impl.implementation nums := by
  intro _
  unfold Spec.postcondition implementation
  refine ⟨_, (List.mergeSort_perm _ _).symm, ?_, rfl⟩
  have ht : ∀ a b c, indexLE nums a b → indexLE nums b c → indexLE nums a c := by
    simp only [indexLE, decide_eq_true_eq]
    intros
    omega
  have htotal : ∀ a b, indexLE nums a b || indexLE nums b a := by
    simp only [indexLE, Bool.or_eq_true, decide_eq_true_eq]
    intros
    omega
  simpa only [indexLE, decide_eq_true_eq] using
    List.sorted_mergeSort ht htotal (List.range nums.length)

end Proof

end P145
