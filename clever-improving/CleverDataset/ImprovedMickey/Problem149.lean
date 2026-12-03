import CleverImports

/-
Function: def sorted_list_sum(lst: List[str]) -> List[str]

Write a function that accepts a list of strings as a parameter,
deletes the strings that have odd lengths from it,
and returns the resulted list with a sorted order,
The list is always a list of strings and never an array of numbers,
and it may contain duplicates.
The order of the list should be ascending by length of each word, and you
should return the list sorted by that rule.
If two words have the same length, sort the list alphabetically.
The function should return a list of strings in sorted order.
You may assume that all words will have the same length.
-/

namespace P149

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List String) : Prop :=
  ∀ a ∈ lst, ∀ b ∈ lst, a.length = b.length

def postcondition
    (lst : List String)
    (h_pre : precondition lst)
    (implementation :
      (lst : List String) →
      (h_pre : precondition lst) →
      List String)
    (result : List String) : Prop :=
  (lst.filter (fun s => s.length % 2 = 0)).Perm result ∧
    result.Pairwise (fun a b =>
      a.length < b.length ∨ (a.length = b.length ∧ a ≤ b))

def problem_spec
    (implementation : List String → List String)
    (lst : List String) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

-- Ground-truth implementation
def wordLE (a b : String) : Bool :=
  decide (a.length < b.length ∨ (a.length = b.length ∧ a ≤ b))

def implementation (lst : List String) : List String :=
  (lst.filter (fun s => s.length % 2 = 0)).mergeSort wordLE

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List String)
: Spec.problem_spec Impl.implementation lst := by
  intro _
  unfold Spec.postcondition implementation
  refine ⟨(List.mergeSort_perm _ _).symm, ?_⟩
  have ht : ∀ a b c, wordLE a b → wordLE b c → wordLE a c := by
    simp only [wordLE, decide_eq_true_eq]
    intro a b c hab hbc
    rcases hab with h | ⟨h, hab⟩
    · left; rcases hbc with hbc | ⟨hbc, _⟩ <;> omega
    · rcases hbc with hbc | ⟨hbc, hle⟩
      · left; omega
      · exact Or.inr ⟨h.trans hbc, le_trans hab hle⟩
  have htotal : ∀ a b, wordLE a b || wordLE b a := by
    simp only [wordLE, Bool.or_eq_true, decide_eq_true_eq]
    intro a b
    rcases lt_trichotomy a.length b.length with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hle | hle
      · exact Or.inl (Or.inr ⟨h, hle⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inr (Or.inl h)
  simpa only [wordLE, decide_eq_true_eq] using
    List.sorted_mergeSort ht htotal (lst.filter (fun s => s.length % 2 = 0))

end Proof

end P149
