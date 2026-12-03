import CleverImports

/-
Function: def get_coords_sorted(lst : list(list(int)), x : int) -> list((int, int))

You are given a 2 dimensional data, as a nested lists,
which is similar to matrix, however, unlike matrices,
each row may contain a different number of columns.
Given lst, and integer x, find integers x in the list,
and return list of tuples, [(x1, y1), (x2, y2) ...] such that
each tuple is a coordinate - (row, columns), starting with 0.
Sort coordinates initially by rows in ascending order.
Also, sort coordinates of the row by columns in descending order.
-/

namespace P087

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List (List Int))
    (x : Int) : Prop :=
  True

def postcondition
    (lst : List (List Int))
    (x : Int)
    (h_pre : precondition lst x)
    (implementation :
      (lst : List (List Int)) →
      (x : Int) →
      (h_pre : precondition lst x) →
      List (Nat × Nat))
    (result : List (Nat × Nat)) : Prop :=
  (∀ i, i < result.length →
      let (row, col) := result[i]!
      row < lst.length ∧
      col < lst[row]!.length ∧
      (lst[row]!)[col]! = x) ∧
    (∀ i, i < lst.length →
      ∀ j, j < lst[i]!.length →
        (lst[i]!)[j]! = x → (i, j) ∈ result) ∧
    (result.map (fun (r, c) => r)).Sorted Nat.le ∧
    (∀ i, i < result.length →
      let (row, col) := result[i]!
      ((result.filter (fun (r, c) => r = row)).map (fun (r, c) => c)).Sorted
        (fun a b => a ≥ b))

def problem_spec
    (implementation : List (List Int) → Int → List (Nat × Nat))
    (lst : List (List Int))
    (x : Int) : Prop :=
  ∀ h_pre : precondition lst x,
    postcondition lst x h_pre
      (fun lst x _ => implementation lst x)
      (implementation lst x)

end Spec

namespace Impl

def implementation (lst: List (List Int)) (x: Int) : List (Nat × Nat) :=
  List.flatten ((List.range lst.length).map (fun i =>
    let row := lst[i]!
    ((List.range row.length).reverse.filter (fun j => row[j]! = x)).map (fun j => (i, j))))

-- Key lemma: filter of flatten by first component (general version)
private lemma filter_flatten_by_fst' {α : Type*} (n : Nat) (f : Nat → List α) (r : Nat) :
    (List.flatten ((List.range n).map (fun i => (f i).map (fun j => (i, j))))).filter (fun p => p.1 = r) =
    if r < n then (f r).map (fun j => (r, j)) else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.filter_append]
    rw [ih]
    simp only [List.map_singleton, List.flatten_singleton]
    have hfilter_eq : (List.map (fun j => (n, j)) (f n)).filter (fun p => decide (p.1 = r)) =
        if r = n then (f n).map (fun j => (r, j)) else [] := by
      by_cases hrn : r = n
      · subst hrn
        simp [List.filter_map]
        congr 1
        simp [Function.comp]
      · simp only [hrn, ite_false]
        simp [List.filter_map, Function.comp]
        simp [show n ≠ r from Ne.symm hrn]
    rw [hfilter_eq]
    by_cases hrn : r = n
    · subst hrn; simp
    · simp only [hrn, ite_false]
      by_cases hr : r < n
      · simp [hr, Nat.lt_succ_of_lt hr]
      · simp [hr]; omega

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List (List Int))
(x: Int)
: Spec.problem_spec Impl.implementation lst x
:= by
  intro h_pre
  unfold Spec.postcondition
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: All elements in result are valid coords with value x
    intro k hk
    have hmem : (implementation lst x)[k]! ∈ implementation lst x := by
      rw [getElem!_pos _ k hk]; exact List.getElem_mem hk
    simp only [implementation, List.mem_flatten, List.mem_map, List.mem_range] at hmem
    obtain ⟨l, ⟨i, hi, rfl⟩, hp_l⟩ := hmem
    rw [List.mem_map] at hp_l
    obtain ⟨j, hj, hp_eq⟩ := hp_l
    simp only [List.mem_filter, List.mem_reverse, List.mem_range] at hj
    obtain ⟨hj_range, hj_eq⟩ := hj
    have hgi : (implementation lst x)[k]! = (i, j) := hp_eq.symm
    rw [hgi]
    exact ⟨hi, hj_range, of_decide_eq_true hj_eq⟩
  · -- Part 2: All x occurrences are in result
    intro i hi j hj hx
    simp only [implementation, List.mem_flatten, List.mem_map, List.mem_range]
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨j, ?_, rfl⟩
    simp only [List.mem_filter, List.mem_reverse, List.mem_range]
    exact ⟨hj, by rw [decide_eq_true_iff]; exact hx⟩
  · -- Part 3: Rows are sorted ascending
    simp only [implementation, List.map_flatten, List.map_map]
    rw [List.Sorted, List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      simp only [List.map_map, Function.comp]
      rw [List.pairwise_map]
      apply List.pairwise_of_forall
      intro a ha; simp
    · rw [List.pairwise_map]
      apply List.pairwise_iff_get.mpr
      intro i j hij a ha b hb
      simp only [Function.comp, List.mem_map] at ha hb
      obtain ⟨⟨r1, c1⟩, ⟨k1, _, hk1⟩, ha_eq⟩ := ha
      obtain ⟨⟨r2, c2⟩, ⟨k2, _, hk2⟩, hb_eq⟩ := hb
      rw [← ha_eq, ← hb_eq]
      have hr1 : r1 = i.val := by
        have := congr_arg Prod.fst hk1; simp at this; exact this.symm
      have hr2 : r2 = j.val := by
        have := congr_arg Prod.fst hk2; simp at this; exact this.symm
      rw [hr1, hr2]; exact Nat.le_of_lt hij
  · -- Part 4: Within each row, columns are sorted descending
    intro k hk
    have hmem : (implementation lst x)[k]! ∈ implementation lst x := by
      rw [getElem!_pos _ k hk]; exact List.getElem_mem hk
    simp only [implementation, List.mem_flatten, List.mem_map, List.mem_range] at hmem
    obtain ⟨l, ⟨i, hi, rfl⟩, hp_l⟩ := hmem
    rw [List.mem_map] at hp_l
    obtain ⟨j, hj, hp_eq⟩ := hp_l
    have hgi : (implementation lst x)[k]! = (i, j) := hp_eq.symm
    rw [hgi]
    simp only [implementation]
    rw [filter_flatten_by_fst']
    simp only [hi, ite_true, List.map_map]
    rw [List.Sorted, List.pairwise_map]
    simp only [Function.comp]
    apply List.Sorted.filter
    rw [List.Sorted, List.pairwise_reverse]
    simp only [List.pairwise_iff_get]
    intro a b hab
    have ha : (List.range (lst[i]!.length)).get a = a.val := List.getElem_range a.isLt
    have hb : (List.range (lst[i]!.length)).get b = b.val := List.getElem_range b.isLt
    rw [ha, hb]; exact Nat.le_of_lt hab

end Proof

end P087
