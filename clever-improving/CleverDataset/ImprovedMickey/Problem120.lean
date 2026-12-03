import CleverImports

/-
Function: def maximum(arr: List[int], k: int) -> List[int]

Given an array arr of integers and an integer k, return the k greatest entries in increasing order,
counting repeated entries separately. Return an empty list when k is zero.
Note:
    1. The length of the array will be in the range of [1, 1000].
    2. The elements in the array will be in the range of [-1000, 1000].
    3. 0 <= k <= len(arr)
-/

namespace P120

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int)
    (k : Int) : Prop :=
  1 ≤ arr.length ∧
    arr.length ≤ 1000 ∧
    (∀ x ∈ arr, -1000 ≤ x ∧ x ≤ 1000) ∧
    0 ≤ k ∧
    k ≤ Int.ofNat arr.length

def postcondition
    (arr : List Int)
    (k : Int)
    (h_pre : precondition arr k)
    (implementation :
      (arr : List Int) →
      (k : Int) →
      (h_pre : precondition arr k) →
      List Int)
    (result : List Int) : Prop :=
  result.length = Int.toNat k ∧
    result.Sorted (· ≤ ·) ∧
    ∃ remaining : List Int,
      List.Perm arr (remaining ++ result) ∧
      ∀ y ∈ remaining, ∀ x ∈ result, y ≤ x

def problem_spec
    (implementation : List Int → Int → List Int)
    (arr : List Int)
    (k : Int) : Prop :=
  ∀ h_pre : precondition arr k,
    postcondition arr k h_pre
      (fun arr k _ => implementation arr k)
      (implementation arr k)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (arr : List Int) (k : Int) : List Int :=
  (arr.mergeSort (· ≤ ·)).drop (arr.length - k.toNat)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
(k: Int)
: Spec.problem_spec Impl.implementation arr k  := by
  intro h_pre
  rcases h_pre with ⟨_, _, _, hk0, hk⟩
  have hkn : k.toNat ≤ arr.length := by
    exact_mod_cast (show (k.toNat : Int) ≤ (arr.length : Int) by simpa using hk)
  unfold Spec.postcondition implementation
  let sorted := arr.mergeSort (· ≤ ·)
  have hs : sorted.Pairwise (· ≤ ·) := List.sorted_mergeSort' (· ≤ ·) arr
  refine ⟨?_, hs.drop, sorted.take (arr.length - k.toNat), ?_, ?_⟩
  · simp only [List.length_drop, List.length_mergeSort]
    omega
  · rw [List.take_append_drop]
    exact (List.mergeSort_perm arr (· ≤ ·)).symm
  · have hsplit := hs
    rw [← List.take_append_drop (arr.length - k.toNat) sorted, List.pairwise_append] at hsplit
    exact hsplit.2.2

end Proof

end P120
