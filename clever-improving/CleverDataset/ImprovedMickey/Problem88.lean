import CleverImports

/-
Function: def sort_array(lst : list(int)) -> list(int)

Given a non-empty list of non-negative integers, return its elements sorted
without modifying the input. Use the first and last values of the input list.
If their sum is odd, sort in ascending order. If it is even, sort in descending order.
-/

namespace P088

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Nat) : Prop :=
  lst.length > 0

def postcondition
    (lst : List Nat)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Nat) →
      (h_pre : precondition lst) →
      List Nat)
    (result : List Nat) : Prop :=
  result.length = lst.length ∧
    (∀ i, i < result.length →
      result[i]! ∈ lst ∧
      lst[i]! ∈ result ∧
      result.count (lst[i]!) = lst.count (lst[i]!)) ∧
    ((lst.head! + lst.getLast!) ≡ 1 [MOD 2] →
      result.Sorted Nat.le) ∧
    ((lst.head! + lst.getLast!) ≡ 0 [MOD 2] →
      result.Sorted (fun a b => a ≥ b))

def problem_spec
    (implementation : List Nat → List Nat)
    (lst : List Nat) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def insertSortedAsc (x : Nat) : List Nat → List Nat
| [] => [x]
| y :: ys =>
  if x ≤ y then
    x :: y :: ys
  else
    y :: insertSortedAsc x ys

def sortAsc : List Nat → List Nat
| [] => []
| x :: xs => insertSortedAsc x (sortAsc xs)

def implementation (lst: List Nat) : List Nat :=
let sorted := sortAsc lst
if (lst.head! + lst.getLast!) % 2 = 1 then
  sorted
else
  sorted.reverse

-- Helper lemmas

private lemma sortAsc_length (l : List Nat) : (sortAsc l).length = l.length := by
  induction l with
  | nil => simp [sortAsc]
  | cons x xs ih =>
    simp only [sortAsc]
    have hins : (insertSortedAsc x (sortAsc xs)).length = (sortAsc xs).length + 1 := by
      induction (sortAsc xs) with
      | nil => simp [insertSortedAsc]
      | cons y ys ih2 =>
        simp only [insertSortedAsc]
        split_ifs <;> simp [ih2]
    simp [hins, ih]

private lemma insertSortedAsc_count (x : Nat) (l : List Nat) (a : Nat) :
    (insertSortedAsc x l).count a = (x :: l).count a := by
  induction l with
  | nil => simp [insertSortedAsc]
  | cons y ys ih =>
    simp only [insertSortedAsc]
    split_ifs with h
    · simp [List.count_cons]
    · simp only [List.count_cons] at *; omega

private lemma sortAsc_count (l : List Nat) (a : Nat) : (sortAsc l).count a = l.count a := by
  induction l with
  | nil => simp [sortAsc]
  | cons x xs ih =>
    simp only [sortAsc]
    rw [insertSortedAsc_count]
    simp [List.count_cons, ih]

private lemma insertSortedAsc_mem (x : Nat) (l : List Nat) (a : Nat) :
    a ∈ insertSortedAsc x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSortedAsc]
  | cons y ys ih =>
    simp only [insertSortedAsc]
    split_ifs with hxy
    · simp
    · simp only [List.mem_cons]; rw [ih]; tauto

private lemma insertSortedAsc_sorted (x : Nat) (l : List Nat) (h : l.Sorted Nat.le) :
    (insertSortedAsc x l).Sorted Nat.le := by
  induction l with
  | nil => simp [insertSortedAsc, List.sorted_singleton]
  | cons y ys ih =>
    simp only [insertSortedAsc]
    split_ifs with hxy
    · apply List.sorted_cons.mpr
      exact ⟨fun b hb => by
        simp at hb
        cases hb with
        | inl heq => rw [heq]; exact hxy
        | inr hmem => exact Nat.le_trans hxy ((List.sorted_cons.mp h).1 b hmem), h⟩
    · have hih := ih (List.sorted_cons.mp h).2
      apply List.sorted_cons.mpr
      exact ⟨fun b hb => by
        rw [insertSortedAsc_mem] at hb
        cases hb with
        | inl heq => rw [heq]; push_neg at hxy; exact Nat.le_of_lt hxy
        | inr hmem => exact (List.sorted_cons.mp h).1 b hmem, hih⟩

private lemma sortAsc_sorted (l : List Nat) : (sortAsc l).Sorted Nat.le := by
  induction l with
  | nil => simp [sortAsc, List.Sorted]
  | cons x xs ih =>
    simp only [sortAsc]
    exact insertSortedAsc_sorted x (sortAsc xs) ih

private lemma reverse_sorted_ge (l : List Nat) (h : l.Sorted Nat.le) :
    l.reverse.Sorted (fun a b => a ≥ b) := by
  induction l with
  | nil => simp [List.Sorted]
  | cons x xs ih =>
    simp only [List.reverse_cons]
    have hxs_sorted : xs.Sorted Nat.le := (List.sorted_cons.mp h).2
    have hrel := (List.sorted_cons.mp h).1
    have ih' := ih hxs_sorted
    simp only [List.Sorted, List.pairwise_append]
    exact ⟨ih', by simp, fun a ha b hb => by
      simp at hb; rw [hb]
      exact hrel a (List.mem_reverse.mp ha)⟩

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Nat)
: Spec.problem_spec Impl.implementation lst
:= by
  intro h_pre
  unfold Spec.postcondition
  have hp : (implementation lst).Perm lst := by
    apply List.perm_iff_count.mpr
    intro x
    unfold implementation
    split_ifs <;> simp [sortAsc_count, List.count_reverse]
  refine ⟨hp.length_eq, ?_, ?_, ?_⟩
  · intro i hi
    have hj : i < lst.length := by simpa only [hp.length_eq] using hi
    refine ⟨?_, ?_, hp.count_eq _⟩
    · apply hp.mem_iff.mp
      rw [getElem!_pos _ i hi]
      exact List.getElem_mem hi
    · apply hp.mem_iff.mpr
      rw [getElem!_pos _ i hj]
      exact List.getElem_mem hj
  · intro hodd
    unfold implementation
    have h : (lst.head! + lst.getLast!) % 2 = 1 := by
      unfold Nat.ModEq at hodd
      omega
    simp only [h, if_true]
    exact sortAsc_sorted lst
  · intro heven
    unfold implementation
    have h : ¬ (lst.head! + lst.getLast!) % 2 = 1 := by
      unfold Nat.ModEq at heven
      omega
    simp only [h, if_false]
    exact reverse_sorted_ge (sortAsc lst) (sortAsc_sorted lst)

end Proof

end P088
