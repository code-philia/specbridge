import CleverImports

/-
Function: def minSubArraySum(nums : list[int]) -> int

Given a non-empty array of integers, find the minimum sum among all its
non-empty contiguous subarrays.
-/

namespace P114

def nonemptyPrefixes : List Int → List (List Int)
| [] => []
| x :: xs => [x] :: (nonemptyPrefixes xs).map (fun pref => x :: pref)

def contiguousSubarrays : List Int → List (List Int)
| [] => []
| xs@(_ :: tail) => nonemptyPrefixes xs ++ contiguousSubarrays tail

def minListInt : List Int → Int
| [] => 0
| x :: xs => xs.foldl min x

namespace Spec

-- Ground-truth specification

def precondition
    (nums : List Int) : Prop :=
  nums.length > 0

def postcondition
    (nums : List Int)
    (h_pre : precondition nums)
    (implementation :
      (nums : List Int) →
      (h_pre : precondition nums) →
      Int)
    (result : Int) : Prop :=
  (∀ subarray ∈ contiguousSubarrays nums,
      result ≤ subarray.sum) ∧
    (∃ subarray ∈ contiguousSubarrays nums,
      result = subarray.sum)

def problem_spec
    (implementation : List Int → Int)
    (nums : List Int) : Prop :=
  ∀ h_pre : precondition nums,
    postcondition nums h_pre
      (fun nums _ => implementation nums)
      (implementation nums)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (nums: List Int) : Int :=
minListInt ((contiguousSubarrays nums).map List.sum)

-- Helper: minListInt relates to List.min?
lemma minListInt_eq_foldl (x : Int) (xs : List Int) :
    minListInt (x :: xs) = xs.foldl min x := by
  simp [minListInt]

-- Helper: minListInt of a non-empty list is the min? value
lemma minListInt_eq_min? (l : List Int) (hl : l ≠ []) :
    l.min? = some (minListInt l) := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [minListInt, List.min?_cons']

-- Helper: minListInt of a non-empty list is ≤ all elements
lemma minListInt_le_mem (l : List Int) (x : Int) (hx : x ∈ l) :
    minListInt l ≤ x := by
  have hl : l ≠ [] := List.ne_nil_of_mem hx
  have hmin : l.min? = some (minListInt l) := minListInt_eq_min? l hl
  exact (List.le_min?_iff hmin).mp (le_refl _) x hx

-- Helper: minListInt of a non-empty list is a member
lemma minListInt_mem (l : List Int) (hl : l ≠ []) :
    minListInt l ∈ l := by
  have heq : l.min? = some (minListInt l) := minListInt_eq_min? l hl
  exact List.min?_mem heq

-- Helper: contiguousSubarrays of non-empty list is non-empty
lemma contiguousSubarrays_nonempty (x : Int) (xs : List Int) :
    contiguousSubarrays (x :: xs) ≠ [] := by
  simp [contiguousSubarrays, nonemptyPrefixes]

-- Helper: [x] is in contiguousSubarrays (x :: xs)
lemma singleton_mem_contiguousSubarrays (x : Int) (xs : List Int) :
    [x] ∈ contiguousSubarrays (x :: xs) := by
  simp [contiguousSubarrays, nonemptyPrefixes]

-- Helper: map of non-empty list is non-empty
lemma map_nonempty {α β : Type*} (f : α → β) (l : List α) (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => contradiction
  | cons x xs => simp

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(nums: List Int)
: Spec.problem_spec Impl.implementation nums
:= by
  intro h_pre
  have hne : nums ≠ [] := by have : 0 < nums.length := h_pre; exact List.ne_nil_of_length_pos this
  unfold Spec.postcondition implementation
  have hc : contiguousSubarrays nums ≠ [] := by
    cases nums with
    | nil => contradiction
    | cons x xs => exact contiguousSubarrays_nonempty x xs
  constructor
  · intro a ha
    exact minListInt_le_mem _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp
      (minListInt_mem ((contiguousSubarrays nums).map List.sum) (by simpa using hc))
    exact ⟨a, ha, he.symm⟩

end Proof

end P114
