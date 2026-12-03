import CleverImports

/-
Function: def search(numbers: List[int]) -> int

You are given a non-empty list of positive integers. Return the greatest integer that is greater than
zero, and has a frequency greater than or equal to the value of the integer itself.
The frequency of an integer is the number of times it appears in the list.
If no such a value exist, return -1.

Public examples
search([4, 1, 2, 2, 3, 1]) → 2
search([1, 2, 2, 3, 3, 3, 4, 4, 4]) → 3
search([5, 5, 4, 4, 4]) → -1
-/

namespace P069

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  numbers ≠ [] ∧ ∀ n ∈ numbers, 0 < n

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      Int)
    (result : Int) : Prop :=
  let qualifies (x : Int) : Prop :=
    0 < x ∧ x ≤ Int.ofNat (numbers.count x)
  (result = -1 ∧ ¬ ∃ x : Int, qualifies x) ∨
  (qualifies result ∧ ∀ x : Int, qualifies x → x ≤ result)

def problem_spec
    (implementation : List Int → Int)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementation (numbers: List Int) : (Int) :=
numbers.foldl (fun best n =>
  if 0 < n ∧ n ≤ numbers.count n then
    max best n
  else
    best) (-1)

-- Helper lemmas
private lemma foldl_max_ge_init (l : List Int) (init : Int) : l.foldl max init ≥ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init x) (ih (max init x))

private lemma foldl_max_ge_mem (l : List Int) (init : Int) (x : Int) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at hx
    cases hx with
    | inl hxy =>
      subst hxy
      exact le_trans (le_max_right init x) (foldl_max_ge_init ys (max init x))
    | inr hxys =>
      exact le_trans (ih (max init y) hxys) (le_refl _)

private lemma foldl_max_mem_or_init (l : List Int) (init : Int) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have := ih (max init x)
    cases this with
    | inl h =>
      rw [h]
      rcases le_or_gt init x with hle | hlt
      · right; simp [max_eq_right hle]
      · left; simp [max_eq_left (le_of_lt hlt)]
    | inr h =>
      right; exact List.mem_cons_of_mem x h

private lemma foldl_max_filter_prop (l : List Int) (init : Int) (p : Int → Prop) [DecidablePred p] :
    l.foldl (fun best n => if p n then max best n else best) init =
    (l.filter (fun n => decide (p n))).foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

private lemma foldl_max_neg1_eq_neg1 (l : List Int) (hall : ∀ x ∈ l, x > 0) :
    l.foldl max (-1) = -1 ↔ l = [] := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
    have hxgt : x > 0 := hall x hx
    have hle : x ≤ l.foldl max (-1) := foldl_max_ge_mem l (-1) x hx
    rw [h] at hle; linarith
  · intro h; simp [h]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Int)
: Spec.problem_spec Impl.implementation numbers
:= by
  intro _
  unfold Spec.postcondition
  have himpl : implementation numbers =
      (numbers.filter (fun n => decide (0 < n ∧ n ≤ numbers.count n))).foldl max (-1) := by
    unfold implementation
    exact foldl_max_filter_prop numbers (-1) _
  rw [himpl]
  let filtered := numbers.filter (fun n => decide (0 < n ∧ n ≤ numbers.count n))
  have hqual : ∀ x, (0 < x ∧ x ≤ (numbers.count x : Int)) ↔ x ∈ filtered := by
    intro x
    simp only [filtered, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      refine ⟨List.count_pos_iff.mp ?_, hx⟩
      omega
    · exact And.right
  rcases foldl_max_mem_or_init filtered (-1) with h | h
  · left
    refine ⟨h, ?_⟩
    rintro ⟨x, hx⟩
    have hle := foldl_max_ge_mem filtered (-1) x ((hqual x).mp hx)
    rw [h] at hle
    omega
  · right
    refine ⟨(hqual _).mpr h, ?_⟩
    intro x hx
    exact foldl_max_ge_mem filtered (-1) x ((hqual x).mp hx)

end Proof

end P069
