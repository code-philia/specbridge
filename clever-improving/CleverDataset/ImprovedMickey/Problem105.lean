import CleverImports

/-
Function: def by_length(arr: List[int]) -> List[string]

Given an array of integers, sort the integers that are between 1 and 9 inclusive,
reverse the resulting array, and then replace each digit by its corresponding name from
"One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine".
Discard other values, preserve repeated occurrences of retained values,
and return an empty list if there are no retained values.
-/

namespace P105

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  True

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      List String)
    (result : List String) : Prop :=
  let digits : List String :=
    ["One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine"]
  (∀ s : String, s ∈ result → s ∈ digits) ∧
  arr.length ≥ result.length ∧
  (∀ x : Nat, ((x : Int) ∈ arr ∧ 1 ≤ x ∧ x ≤ 9) → digits[x - 1]! ∈ result) ∧
  List.Sorted Int.le
    ((result.map (fun s => ((digits.idxOf s + 1 : Nat) : Int))).reverse)

def problem_spec
    (implementation : List Int → List String)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

-- Ground-truth implementation
def names : List String :=
  ["One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine"]

def valid (arr : List Int) : List Int :=
  arr.filter (fun x => decide (1 ≤ x ∧ x ≤ 9))

def descending (arr : List Int) : List Int :=
  (valid arr).mergeSort (fun a b => decide (b ≤ a))

def implementation (arr : List Int) : List String :=
  (descending arr).map (fun x => names[x.toNat - 1]!)

lemma valid_mem (arr : List Int) (x : Int) (hx : x ∈ descending arr) :
    x ∈ arr ∧ 1 ≤ x ∧ x ≤ 9 := by
  simpa only [descending, List.mem_mergeSort, valid, List.mem_filter,
    decide_eq_true_eq] using hx

lemma name_mem (x : Int) (hx : 1 ≤ x ∧ x ≤ 9) :
    names[x.toNat - 1]! ∈ names := by
  obtain ⟨h1,h9⟩ := hx
  interval_cases x <;> decide

lemma rank_name (x : Int) (hx : 1 ≤ x ∧ x ≤ 9) :
    ((names.idxOf names[x.toNat - 1]! + 1 : Nat) : Int) = x := by
  obtain ⟨h1,h9⟩ := hx
  interval_cases x <;> decide

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr
:= by
  intro _
  change (∀ s ∈ implementation arr, s ∈ names) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact name_mem x (valid_mem arr x hx).2
  · simpa [implementation, descending, valid] using List.length_filter_le
      (fun x : Int => decide (1 ≤ x ∧ x ≤ 9)) arr
  · rintro x ⟨hx, h1, h9⟩
    apply List.mem_map.mpr
    refine ⟨(x : Int), ?_, by simp [names]⟩
    simp only [descending, List.mem_mergeSort, valid, List.mem_filter, decide_eq_true_eq]
    exact ⟨hx, by omega, by omega⟩
  · have he : (implementation arr).map (fun s => ((names.idxOf s + 1 : Nat) : Int)) =
        descending arr := by
      rw [implementation, List.map_map]
      conv_rhs => rw [← List.map_id (descending arr)]
      apply List.map_congr_left
      intro x hx
      exact rank_name x (valid_mem arr x hx).2
    change List.Sorted Int.le ((implementation arr).map
      (fun s => ((names.idxOf s + 1 : Nat) : Int))).reverse
    rw [he]
    apply List.pairwise_reverse.mpr
    simpa only [descending, decide_eq_true_eq] using
      (List.sorted_mergeSort (le := fun a b : Int => decide (b ≤ a))
        (by intros; simp_all; omega) (by intros; simp; omega) (valid arr))

end Proof

end P105
