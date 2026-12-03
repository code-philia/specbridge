import CleverImports

/-
Function: def next_smallest(lst: List[int]) -> Optional[int]

You are given a list of integers.
Return the second smallest distinct value as `some value`.
Return `none` if the list has fewer than two distinct values.
-/

namespace P090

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
      Option Int)
    (result : Option Int) : Prop :=
  match result with
    | none =>
        ¬ (∃ i j,
            i < lst.length ∧
            j < lst.length ∧
            i ≠ j ∧
            lst.get! i < lst.get! j)
    | some x =>
        let smaller_els := lst.filter (· < x)
        0 < smaller_els.length ∧
          smaller_els.all (fun y => y = smaller_els.get! 0)

def problem_spec
    (implementation : List Int → Option Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst: List Int) : Option Int :=
  let update (state : Option Int × Option Int) (x : Int) : Option Int × Option Int :=
    match state with
    | (none, _) => (some x, none)
    | (some smallest, second) =>
      if x < smallest then
        (some x, some smallest)
      else if x = smallest then
        (some smallest, second)
      else
        match second with
        | none => (some smallest, some x)
        | some currentSecond =>
          if x < currentSecond then
            (some smallest, some x)
          else
            (some smallest, some currentSecond)
  (lst.foldl update (none, none)).2

-- The update step as a standalone function
def myUpdate (state : Option Int × Option Int) (x : Int) : Option Int × Option Int :=
  match state with
  | (none, _) => (some x, none)
  | (some smallest, second) =>
    if x < smallest then
      (some x, some smallest)
    else if x = smallest then
      (some smallest, second)
    else
      match second with
      | none => (some smallest, some x)
      | some currentSecond =>
        if x < currentSecond then
          (some smallest, some x)
        else
          (some smallest, some currentSecond)

-- Invariant: what the fold state means
inductive myInv : (Option Int × Option Int) → List Int → Prop
  | empty : myInv (none, none) []
  | singleton (s : Int) (lst : List Int)
      (hmem : s ∈ lst)
      (hall : ∀ y ∈ lst, y = s) :
      myInv (some s, none) lst
  | two (s sec : Int) (lst : List Int)
      (hmem_s : s ∈ lst)
      (hmem_sec : sec ∈ lst)
      (hlt : s < sec)
      (hall_lt : ∀ y ∈ lst, y < sec → y = s)
      (hall_ge : ∀ y ∈ lst, s ≤ y) :
      myInv (some s, some sec) lst

lemma myInv_nil : myInv (none, none) [] := myInv.empty

-- Key lemma: myUpdate preserves the invariant
lemma myInv_update (state : Option Int × Option Int) (lst : List Int) (elem : Int)
    (h : myInv state lst) : myInv (myUpdate state elem) (lst ++ [elem]) := by
  cases h with
  | empty =>
    simp only [myUpdate]
    exact myInv.singleton elem [elem]
      (List.mem_singleton.mpr rfl)
      (fun y hy => List.mem_singleton.mp hy)
  | singleton s lst hmem hall =>
    simp only [myUpdate]
    by_cases hlt : elem < s
    · -- new state: (some elem, some s)
      rw [if_pos hlt]
      apply myInv.two
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact List.mem_append_left _ hmem
      · exact hlt
      · -- ∀ y ∈ lst ++ [elem], y < s → y = elem
        -- Note: after rcases | rfl, 'elem' is replaced by 'y'
        intro y hy hyx
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · -- y ∈ lst: hall y hy : y = s, but y < s, contradiction
          have heq := hall y hy; rw [heq] at hyx; exact absurd hyx (lt_irrefl s)
        · -- y = elem (elem replaced by y): goal is y = y
          rfl
      · -- ∀ y ∈ lst ++ [elem], elem ≤ y
        -- Note: after rcases | rfl, 'elem' is replaced by 'y'
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · have heq := hall y hy; rw [heq]; exact le_of_lt hlt
        · -- y = elem (elem replaced by y): goal is y ≤ y
          exact le_refl y
    · rw [if_neg hlt]
      by_cases heq : elem = s
      · -- new state: (some s, none)
        rw [if_pos heq]
        apply myInv.singleton
        · exact List.mem_append_left _ hmem
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hall y hy
          · -- y = elem (elem replaced by y): goal is y = s
            -- heq : y = s (after substitution)
            exact heq
      · -- x > s, new state: (some s, some elem)
        rw [if_neg heq]
        have hgt : s < elem := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        apply myInv.two
        · exact List.mem_append_left _ hmem
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · exact hgt
        · -- ∀ y ∈ lst ++ [elem], y < elem → y = s
          intro y hy hyx
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hall y hy
          · -- y = elem (elem replaced by y): hyx : y < y, goal: y = s
            exact absurd hyx (lt_irrefl y)
        · -- ∀ y ∈ lst ++ [elem], s ≤ y
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · have heq' := hall y hy; rw [heq']
          · -- y = elem (elem replaced by y): goal: s ≤ y
            exact le_of_lt hgt
  | two s sec lst hmem_s hmem_sec hlt_s_sec hall_lt hall_ge =>
    simp only [myUpdate]
    by_cases hlt : elem < s
    · -- new state: (some elem, some s)
      rw [if_pos hlt]
      apply myInv.two
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact List.mem_append_left _ hmem_s
      · exact hlt
      · -- ∀ y ∈ lst ++ [elem], y < s → y = elem
        intro y hy hyx
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · have hys := hall_ge y hy
          exact absurd hyx (not_lt.mpr hys)
        · -- y = elem (elem replaced by y): hyx : y < s, goal: y = y
          rfl
      · -- ∀ y ∈ lst ++ [elem], elem ≤ y
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact le_of_lt (lt_of_lt_of_le hlt (hall_ge y hy))
        · -- y = elem (elem replaced by y): goal: y ≤ y
          exact le_refl y
    · rw [if_neg hlt]
      by_cases heq : elem = s
      · -- new state: (some s, some sec)
        rw [if_pos heq]
        apply myInv.two
        · exact List.mem_append_left _ hmem_s
        · exact List.mem_append_left _ hmem_sec
        · exact hlt_s_sec
        · -- ∀ y ∈ lst ++ [elem], y < sec → y = s
          intro y hy hyx
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hall_lt y hy hyx
          · -- y = elem (elem replaced by y): heq : y = s, hyx : y < sec
            -- goal: y = s
            exact heq
        · -- ∀ y ∈ lst ++ [elem], s ≤ y
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hall_ge y hy
          · -- y = elem (elem replaced by y): heq : y = s, goal: s ≤ y
            rw [← heq]
      · -- elem > s
        rw [if_neg heq]
        have hgt : s < elem := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        by_cases hlt2 : elem < sec
        · -- s < elem < sec: new state (some s, some elem)
          rw [if_pos hlt2]
          apply myInv.two
          · exact List.mem_append_left _ hmem_s
          · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact hgt
          · -- ∀ y ∈ lst ++ [elem], y < elem → y = s
            intro y hy hyx
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hall_lt y hy (lt_trans hyx hlt2)
            · -- y = elem (elem replaced by y): hyx : y < y, goal: y = s
              exact absurd hyx (lt_irrefl y)
          · -- ∀ y ∈ lst ++ [elem], s ≤ y
            intro y hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hall_ge y hy
            · -- y = elem (elem replaced by y): goal: s ≤ y
              exact le_of_lt hgt
        · -- elem >= sec: new state (some s, some sec)
          rw [if_neg hlt2]
          apply myInv.two
          · exact List.mem_append_left _ hmem_s
          · exact List.mem_append_left _ hmem_sec
          · exact hlt_s_sec
          · -- ∀ y ∈ lst ++ [elem], y < sec → y = s
            intro y hy hyx
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hall_lt y hy hyx
            · -- y = elem (elem replaced by y): hyx : y < sec, hlt2 : ¬ y < sec
              exact absurd hyx (not_lt.mpr (not_lt.mp hlt2))
          · -- ∀ y ∈ lst ++ [elem], s ≤ y
            intro y hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hall_ge y hy
            · -- y = elem (elem replaced by y): goal: s ≤ y
              exact le_of_lt hgt

lemma foldl_eq_myUpdate_foldl (lst : List Int) :
    lst.foldl
      (fun state x =>
        match state with
        | (none, _) => (some x, none)
        | (some smallest, second) =>
          if x < smallest then (some x, some smallest)
          else if x = smallest then (some smallest, second)
          else match second with
            | none => (some smallest, some x)
            | some currentSecond =>
              if x < currentSecond then (some smallest, some x)
              else (some smallest, some currentSecond))
      (none, none) =
    lst.foldl myUpdate (none, none) := by
  rfl

lemma foldl_myInv (lst : List Int) : myInv (lst.foldl myUpdate (none, none)) lst := by
  induction lst using List.reverseRecOn with
  | nil => exact myInv_nil
  | append_singleton lst' x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact myInv_update _ lst' x ih

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst
:= by
  intro _
  unfold Spec.postcondition implementation
  dsimp only
  rw [foldl_eq_myUpdate_foldl]
  have hinv := foldl_myInv lst
  match hst : lst.foldl myUpdate (none, none) with
  | (none, none) =>
    rw [hst] at hinv
    cases hinv with
    | empty => simp
  | (none, some sec) =>
    rw [hst] at hinv
    cases hinv
  | (some s, none) =>
    rw [hst] at hinv
    cases hinv with
    | singleton s lst hmem hall =>
      rintro ⟨i, j, hi, hj, _, hij⟩
      have hi' : lst.get! i = s := by
        rw [List.get!_eq_getElem!, getElem!_pos _ i hi]
        exact hall _ (List.getElem_mem hi)
      have hj' : lst.get! j = s := by
        rw [List.get!_eq_getElem!, getElem!_pos _ j hj]
        exact hall _ (List.getElem_mem hj)
      omega
  | (some s, some sec) =>
    rw [hst] at hinv
    cases hinv with
    | two s sec lst hmem_s hmem_sec hlt hall_lt hall_ge =>
      let smaller := lst.filter (· < sec)
      have hs : s ∈ smaller := by simp [smaller, hmem_s, hlt]
      have hlen : 0 < smaller.length := List.length_pos_of_mem hs
      have heq : ∀ y ∈ smaller, y = s := by
        intro y hy
        have hy' := List.mem_filter.mp hy
        exact hall_lt y hy'.1 (of_decide_eq_true hy'.2)
      have hhead : smaller.get! 0 = s := by
        rw [List.get!_eq_getElem!, getElem!_pos _ 0 hlen]
        exact heq _ (List.getElem_mem hlen)
      refine ⟨hlen, ?_⟩
      apply List.all_eq_true.mpr
      intro y hy
      apply decide_eq_true
      exact (heq y hy).trans hhead.symm

end Proof

end P090
