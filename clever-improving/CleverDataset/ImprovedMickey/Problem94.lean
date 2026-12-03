import CleverImports

/-
Function: def sum_largest_prime(lst : list[int]) -> int

Given a list of non-negative integers, find the largest prime value and
return the sum of its decimal digits. This requirement applies when the list
contains a prime.
-/

namespace P094

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Nat) : Prop :=
  True

def postcondition
    (lst : List Nat)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Nat) →
      (h_pre : precondition lst) →
      Nat)
    (result : Nat) : Prop :=
  lst.any (fun num => Nat.Prime num) →
      result > 0 ∧
        ∃ i, i < lst.length ∧ Nat.Prime (lst.get! i) ∧
          (∀ j, j < lst.length ∧ Nat.Prime (lst.get! j) → lst.get! j ≤ lst.get! i) ∧
          result = (Nat.digits 10 (lst.get! i)).sum

def problem_spec
    (implementation : List Nat → Nat)
    (lst : List Nat) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst: List Nat) : Nat :=
let largestPrime := lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) 0
if largestPrime = 0 then 0 else (Nat.digits 10 largestPrime).sum

-- Helper lemmas for the proof

private lemma foldl_prime_max_ge_init (lst : List Nat) (init : Nat) :
    init ≤ lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) init := by
  induction lst generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · exact le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih init

private lemma foldl_prime_max_mono (lst : List Nat) (a b : Nat) (hab : a ≤ b) :
    lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) a ≤
    lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) b := by
  induction lst generalizing a b with
  | nil => simp; exact hab
  | cons h t ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with hp
    · exact sup_le_sup_right hab _
    · exact hab

private lemma foldl_prime_max_ge (lst : List Nat) (init : Nat) (x : Nat)
    (hx_mem : x ∈ lst) (hx_prime : Nat.Prime x) :
    x ≤ lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) init := by
  induction lst generalizing init with
  | nil => simp at hx_mem
  | cons h t ih =>
    simp only [List.foldl_cons, List.mem_cons] at *
    cases hx_mem with
    | inl heq =>
      subst heq
      simp only [hx_prime, ↓reduceIte]
      exact le_trans (Nat.le_max_right _ _) (foldl_prime_max_ge_init t _)
    | inr hmem =>
      split_ifs with hp
      · exact ih (Nat.max init h) hmem
      · exact ih init hmem

private lemma foldl_prime_max_cases (lst : List Nat) (init : Nat) :
    lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) init = init ∨
    (∃ x ∈ lst, Nat.Prime x ∧ init ≤ x ∧
      lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) init = x) := by
  induction lst generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    by_cases hp : Nat.Prime hd
    · rw [show (if Nat.Prime hd then Nat.max init hd else init) = Nat.max init hd from by simp [hp]]
      rcases ih (Nat.max init hd) with h | ⟨x, hx_mem, hx_prime, hx_ge, hx_eq⟩
      · rcases le_or_gt init hd with hle | hlt
        · right
          refine ⟨hd, List.mem_cons_self, hp, hle, ?_⟩
          rw [h]; exact Nat.max_eq_right hle
        · left
          rw [h]; exact Nat.max_eq_left (Nat.le_of_lt hlt)
      · right
        refine ⟨x, List.mem_cons_of_mem _ hx_mem, hx_prime, ?_, hx_eq⟩
        exact le_trans (Nat.le_max_left _ _) hx_ge
    · rw [show (if Nat.Prime hd then Nat.max init hd else init) = init from by simp [hp]]
      rcases ih init with h | ⟨x, hx_mem, hx_prime, hx_ge, hx_eq⟩
      · left; exact h
      · right; exact ⟨x, List.mem_cons_of_mem _ hx_mem, hx_prime, hx_ge, hx_eq⟩

private lemma foldl_prime_max_zero (lst : List Nat) (h : ¬ lst.any (fun num => Nat.Prime num)) :
    lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) 0 = 0 := by
  induction lst with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true] at *
    push_neg at h
    obtain ⟨hd_not, htl_not⟩ := h
    have hd_not' : ¬ Nat.Prime hd := by
      intro hp; exact hd_not (decide_eq_true_iff.mpr hp)
    simp only [hd_not', ↓reduceIte]
    apply ih; intro hany; exact htl_not hany

private lemma digit_sum_pos (n : Nat) (hn : n ≥ 2) : 0 < (Nat.digits 10 n).sum := by
  have hne : n ≠ 0 := by omega
  have hdigits_ne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hlast_ne_zero : (Nat.digits 10 n).getLast hdigits_ne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 hne
  have hmem : (Nat.digits 10 n).getLast hdigits_ne ∈ Nat.digits 10 n :=
    List.getLast_mem hdigits_ne
  calc 0 < (Nat.digits 10 n).getLast hdigits_ne := Nat.pos_of_ne_zero hlast_ne_zero
    _ ≤ (Nat.digits 10 n).sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Nat)
: Spec.problem_spec Impl.implementation lst
:= by
  intro _
  unfold Spec.postcondition implementation
  simp only
  set lp := lst.foldl (fun acc num => if Nat.Prime num then Nat.max acc num else acc) 0 with hlp_def
  intro hany
  have hlp_ne_zero : lp ≠ 0 := by
    simp only [List.any_eq_true] at hany
    obtain ⟨x, hx_mem, hx_prime⟩ := hany
    simp only [decide_eq_true_eq] at hx_prime
    have hxlp : x ≤ lp := by
      rw [hlp_def]; exact foldl_prime_max_ge lst 0 x hx_mem hx_prime
    have hx_pos : 0 < x := Nat.Prime.pos hx_prime
    omega
  simp only [hlp_ne_zero, ↓reduceIte]
  -- lp is a prime in lst
  have hlp_cases : lp = 0 ∨ (∃ x ∈ lst, Nat.Prime x ∧ 0 ≤ x ∧ lp = x) := by
    rcases foldl_prime_max_cases lst 0 with h | ⟨x, hx_mem, hx_prime, hx_ge, hx_eq⟩
    · left; rw [hlp_def]; exact h
    · right; exact ⟨x, hx_mem, hx_prime, hx_ge, hlp_def.trans hx_eq⟩
  rcases hlp_cases with heq | ⟨x, hx_mem, hx_prime, _, hx_eq⟩
  · exact absurd heq hlp_ne_zero
  · -- lp = x, x ∈ lst, x is prime
    have hlp_in_lst : lp ∈ lst := hx_eq ▸ hx_mem
    have hlp_prime : Nat.Prime lp := hx_eq ▸ hx_prime
    have hlp_ge_two : 2 ≤ lp := Nat.Prime.two_le hlp_prime
    constructor
    · exact digit_sum_pos lp hlp_ge_two
    · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hlp_in_lst
      -- hi_eq : lst[i] = lp
      refine ⟨i, hi_lt, ?_, ?_, ?_⟩
      · -- lst.get! i is prime
        simp only [List.get!_eq_getElem!]
        rw [getElem!_pos lst i hi_lt, hi_eq]
        exact hlp_prime
      · -- lst.get! i is the max prime
        intro j ⟨hj_lt, hj_prime⟩
        simp only [List.get!_eq_getElem!] at *
        rw [getElem!_pos lst j hj_lt] at hj_prime
        rw [getElem!_pos lst j hj_lt, getElem!_pos lst i hi_lt, hi_eq]
        exact foldl_prime_max_ge lst 0 lst[j] (List.getElem_mem hj_lt) hj_prime
      · -- result = digit sum of lst.get! i
        simp only [List.get!_eq_getElem!]
        rw [getElem!_pos lst i hi_lt, hi_eq]

end Proof

end P094
