import CleverImports

/-
Function: def common(l1: List[Int], l2: List[Int]) -> List[Int]

Return sorted unique common elements for two lists.

Public examples
common([1, 4, 3, 34, 653, 2, 5], [5, 7, 1, 5, 9, 653, 121]) → [1, 5, 653]
common([5, 3, 2, 8], [3, 2]) → [2, 3]
-/

namespace P058

namespace Spec

-- Ground-truth specification

def precondition
    (l1 l2 : List Int) : Prop :=
  let is_unique (result: List Int) :=
    ∀ i j, i < result.length → j < result.length →
    i ≠ j → result[i]! ≠ result[j]!;
  let is_sorted (result: List Int) :=
    ∀ i, i < result.length - 1 →
    result[i]! ≤ result[i + 1]!;
  -- input condition
  True

def postcondition
    (l1 l2 : List Int)
    (h_pre : precondition l1 l2)
    (implementation :
      (l1 l2 : List Int) →
      (h_pre : precondition l1 l2) →
      List Int)
    (result : List Int) : Prop :=
  let is_unique (result: List Int) :=
    ∀ i j, i < result.length → j < result.length →
    i ≠ j → result[i]! ≠ result[j]!;
  let is_sorted (result: List Int) :=
    ∀ i, i < result.length - 1 →
    result[i]! ≤ result[i + 1]!;
  -- input condition
  is_unique result ∧
    is_sorted result ∧
    (∀ i : Int, i ∈ result ↔ i ∈ l1 ∧ i ∈ l2)

def problem_spec
    (implementation : List Int → List Int → List Int)
    (l1 l2 : List Int) : Prop :=
  ∀ h_pre : precondition l1 l2,
    postcondition l1 l2 h_pre
      (fun l1 l2 _ => implementation l1 l2)
      (implementation l1 l2)

end Spec

namespace Impl

-- Ground-truth implementation
def insertSortedUnique (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
      if x = y then
        y :: ys
      else if x < y then
        x :: y :: ys
      else
        y :: insertSortedUnique x ys

def sortUnique : List Int → List Int
  | [] => []
  | x :: xs => insertSortedUnique x (sortUnique xs)

def implementation (l1 l2: List Int) : List Int :=
  sortUnique (l1.filter (fun x => decide (x ∈ l2)))

end Impl

namespace Proof

private lemma mem_insertSortedUnique (x z : Int) (l : List Int) :
    z ∈ Impl.insertSortedUnique x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [Impl.insertSortedUnique]
  | cons a t ih =>
      simp only [Impl.insertSortedUnique]
      split_ifs with h1 h2
      all_goals simp only [List.mem_cons]
      all_goals (try rw [h1])
      all_goals (try rw [ih])
      all_goals tauto

private lemma mem_sortUnique (x : Int) (l : List Int) :
    x ∈ Impl.sortUnique l ↔ x ∈ l := by
  induction l with
  | nil => simp [Impl.sortUnique]
  | cons h t ih =>
      simp only [Impl.sortUnique, List.mem_cons, mem_insertSortedUnique, ih]

private lemma insertSortedUnique_sorted (x : Int) (l : List Int)
    (h : List.Sorted (· ≤ ·) l) :
    List.Sorted (· ≤ ·) (Impl.insertSortedUnique x l) := by
  induction l with
  | nil => simp [Impl.insertSortedUnique, List.Sorted]
  | cons a t ih =>
      simp only [Impl.insertSortedUnique]
      split_ifs with h1 h2
      · exact h
      · rw [List.sorted_cons]
        refine ⟨?_, h⟩
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact le_of_lt h2
        · linarith [(List.sorted_cons.mp h).1 b hb]
      · rw [List.sorted_cons]
        have hst : List.Sorted (· ≤ ·) t := (List.sorted_cons.mp h).2
        refine ⟨?_, ih hst⟩
        intro b hb
        rw [mem_insertSortedUnique] at hb
        rcases hb with rfl | hb
        · exact le_of_lt (by omega)
        · exact (List.sorted_cons.mp h).1 b hb

private lemma sortUnique_sorted (l : List Int) :
    List.Sorted (· ≤ ·) (Impl.sortUnique l) := by
  induction l with
  | nil => simp [Impl.sortUnique, List.Sorted]
  | cons x xs ih =>
      simp only [Impl.sortUnique]
      exact insertSortedUnique_sorted x (Impl.sortUnique xs) ih

private lemma insertSortedUnique_nodup_of_sorted (x : Int) (l : List Int)
    (hs : List.Sorted (· ≤ ·) l) (hnd : l.Nodup) :
    (Impl.insertSortedUnique x l).Nodup := by
  induction l with
  | nil => simp [Impl.insertSortedUnique]
  | cons a t ih =>
      simp only [Impl.insertSortedUnique]
      split_ifs with h1 h2
      · exact hnd
      · simp only [List.nodup_cons] at hnd ⊢
        refine ⟨?_, hnd⟩
        simp only [List.mem_cons]
        push_neg
        refine ⟨ne_of_lt h2, ?_⟩
        intro hxt
        have hall := (List.sorted_cons.mp hs).1
        linarith [hall x hxt]
      · simp only [List.nodup_cons] at hnd ⊢
        have hst : List.Sorted (· ≤ ·) t := (List.sorted_cons.mp hs).2
        refine ⟨?_, ih hst hnd.2⟩
        rw [mem_insertSortedUnique]
        push_neg
        exact ⟨Ne.symm h1, hnd.1⟩

private lemma sortUnique_nodup (l : List Int) : (Impl.sortUnique l).Nodup := by
  induction l with
  | nil => simp [Impl.sortUnique]
  | cons x xs ih =>
      simp only [Impl.sortUnique]
      exact insertSortedUnique_nodup_of_sorted x (Impl.sortUnique xs) (sortUnique_sorted xs) ih

private lemma sorted_spec_sorted (l : List Int) (hs : List.Sorted (· ≤ ·) l) :
    ∀ i, i < l.length - 1 → l[i]! ≤ l[i + 1]! := by
  intro i hi
  have hi1 : i + 1 < l.length := by omega
  have hi0 : i < l.length := by omega
  rw [getElem!_pos l i hi0, getElem!_pos l (i + 1) hi1]
  rw [List.Sorted, List.pairwise_iff_get] at hs
  have hlt : (⟨i, hi0⟩ : Fin l.length) < ⟨i + 1, hi1⟩ := Fin.mk_lt_mk.mpr (by omega)
  have h : l.get ⟨i, hi0⟩ ≤ l.get ⟨i + 1, hi1⟩ := hs ⟨i, hi0⟩ ⟨i + 1, hi1⟩ hlt
  simp only [List.get_eq_getElem] at h
  exact h

private lemma nodup_spec_unique (l : List Int) (hnd : l.Nodup) :
    ∀ i j, i < l.length → j < l.length → i ≠ j → l[i]! ≠ l[j]! := by
  intro i j hi hj hij heq
  rw [getElem!_pos l i hi, getElem!_pos l j hj] at heq
  exact hij ((hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp heq)

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(l1 l2: List Int)
: Spec.problem_spec Impl.implementation l1 l2
:=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_spec_unique _ (sortUnique_nodup _)
  · exact sorted_spec_sorted _ (sortUnique_sorted _)
  · intro i
    simp only [mem_sortUnique, List.mem_filter, decide_eq_true_eq]

end Proof

end P058
