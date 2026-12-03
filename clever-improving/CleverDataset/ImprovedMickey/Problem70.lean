import CleverImports

/-
Function: def strange_sort_list(lst: List[int]) -> List[int]

Return all input integers by alternately taking one occurrence of the smallest
and the largest remaining value, starting with the smallest. Keep duplicates.
An empty input gives an empty list.

Public examples
strange_sort_list([1, 2, 3, 4]) → [1, 4, 2, 3]
strange_sort_list([5, 5, 5, 5]) → [5, 5, 5, 5]
strange_sort_list([]) → []
-/

namespace P070

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Int) : Prop :=
  True

def postcondition
    (lst : List Int)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Int) →
      (h_pre : precondition lst) →
      List Int)
    (result : List Int) : Prop :=
  let sorted_lst := lst.mergeSort
  (List.Perm lst result)
    ∧ (∀ i, (0 ≤ i ∧ i < lst.length ∧ i % 2 = 0) →
        result[i]! = sorted_lst[i / 2]!)
    ∧ (∀ i, (0 ≤ i ∧ i < lst.length ∧ i % 2 = 1) →
        result[i]! = sorted_lst[lst.length - (i - 1) / 2 - 1]!)

def problem_spec
    (implementation : List Int → List Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst: List Int): List Int :=
  let sorted_lst := lst.mergeSort
  (List.range lst.length).map fun i =>
    if i % 2 = 0 then
      sorted_lst[i / 2]!
    else
      sorted_lst[lst.length - (i - 1) / 2 - 1]!

-- Bijection on Fin n used to prove the permutation property:
-- even index i maps to i/2, odd index i maps to n-(i-1)/2-1
private def strangeSortPerm (n : Nat) : Equiv.Perm (Fin n) where
  toFun i :=
    if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩
    else ⟨n - (i.val - 1) / 2 - 1, by omega⟩
  invFun j :=
    if h : j.val * 2 < n then ⟨j.val * 2, by omega⟩
    else ⟨(n - 1 - j.val) * 2 + 1, by have := j.isLt; omega⟩
  left_inv := by
    intro i; simp only [Fin.ext_iff]
    by_cases h : i.val % 2 = 0
    · have hlt : i.val / 2 * 2 < n := by omega
      simp only [h, ite_true, hlt, dite_true]; omega
    · have hge : ¬((n - (i.val - 1) / 2 - 1) * 2 < n) := by omega
      simp only [h, ite_false, hge, dite_false]; omega
  right_inv := by
    intro j; simp only [Fin.ext_iff]
    by_cases h : j.val * 2 < n
    · have heven : j.val * 2 % 2 = 0 := by omega
      simp only [h, dite_true, heven, ite_true]; omega
    · have hne : ¬((n - 1 - j.val) * 2 + 1) % 2 = 0 := by omega
      simp only [h, dite_false, hne, ite_false]; omega

-- The strange-sort result of a list s is a permutation of s
private lemma strange_sort_perm_aux (s : List Int) (n : Nat) (hn : s.length = n) :
    ((List.range n).map fun i =>
      if i % 2 = 0 then s[i / 2]! else s[n - (i - 1) / 2 - 1]!).Perm s := by
  subst hn
  have hresult : (List.range s.length).map (fun i =>
      if i % 2 = 0 then s[i / 2]! else s[s.length - (i - 1) / 2 - 1]!) =
    List.ofFn (s.get ∘ (strangeSortPerm s.length)) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange]
    simp only [List.map_map]
    congr 1; funext i
    simp only [Function.comp, strangeSortPerm, Equiv.coe_fn_mk]
    split_ifs with h
    · rw [getElem!_pos s (i.val / 2) (by omega)]
      simp [List.get_eq_getElem]
    · rw [getElem!_pos s (s.length - (i.val - 1) / 2 - 1) (by have := i.isLt; omega)]
      simp [List.get_eq_getElem]
  rw [hresult]
  conv_rhs => rw [← List.ofFn_get s]
  exact Equiv.Perm.ofFn_comp_perm (strangeSortPerm s.length) s.get

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  simp only []
  refine ⟨?_, ?_, ?_⟩
  · -- Perm lst result: result is a permutation of lst
    -- result.Perm sorted_lst (via strangeSortPerm bijection)
    -- sorted_lst.Perm lst (from mergeSort_perm)
    have hperm_result : ((List.range lst.length).map fun i =>
        if i % 2 = 0 then lst.mergeSort[i / 2]!
        else lst.mergeSort[lst.length - (i - 1) / 2 - 1]!).Perm lst.mergeSort :=
      strange_sort_perm_aux lst.mergeSort lst.length (List.length_mergeSort lst)
    have hperm_sorted : lst.mergeSort.Perm lst :=
      List.mergeSort_perm lst (fun a b => decide (a ≤ b))
    exact (hperm_result.trans hperm_sorted).symm
  · -- Even indices: result[i]! = sorted_lst[i/2]!
    intro i ⟨_, hi_lt, hi_even⟩
    rw [getElem!_pos _ i (by simp [hi_lt])]
    rw [List.getElem_map, List.getElem_range (by simp [hi_lt])]
    simp [hi_even]
  · -- Odd indices: result[i]! = sorted_lst[lst.length - (i-1)/2 - 1]!
    intro i ⟨_, hi_lt, hi_odd⟩
    rw [getElem!_pos _ i (by simp [hi_lt])]
    rw [List.getElem_map, List.getElem_range (by simp [hi_lt])]
    simp [show ¬(i % 2 = 0) from by omega]

end Proof

end P070
