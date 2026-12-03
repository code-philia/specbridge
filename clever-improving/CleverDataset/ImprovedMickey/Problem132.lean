import CleverImports

/-
Function: def is_nested(string: str) -> Bool

Create a function that takes a string as input which contains only parentheses.
The function should return True if and only if there is a valid subsequence of parentheses
where at least one pair of parentheses is nested inside another pair.
Equivalently, four positions in strictly increasing order must spell
"(())". The positions need not be consecutive.
-/

namespace P132

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  string.toList.all (fun x => x = '(' ∨ x = ')')

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      ∃ before between₁ between₂ between₃ after : List Char,
        string.toList =
          before ++ '(' :: between₁ ++ '(' :: between₂ ++ ')' :: between₃ ++ ')' :: after

def problem_spec
    (implementation : String → Bool)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s : String) : Bool :=
  decide (['(', '(', ')', ')'].Sublist s.toList)

private lemma cons_sublist_split {a : Char} {xs ys : List Char} :
    (a :: xs).Sublist ys ↔ ∃ before tail, ys = before ++ a :: tail ∧ xs.Sublist tail := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    constructor
    · intro h
      cases h with
      | cons _ h =>
        obtain ⟨before, tail, he, ht⟩ := ih.mp h
        exact ⟨y :: before, tail, by simp [he], ht⟩
      | cons₂ _ h => exact ⟨[], ys, rfl, h⟩
    · rintro ⟨before, tail, he, ht⟩
      rw [he]
      exact (ht.cons₂ a).trans (List.sublist_append_right before (a :: tail))

end Impl

namespace Proof

open Impl

theorem nested_iff_sublist (string : String) :
    (∃ before between₁ between₂ between₃ after : List Char,
      string.toList =
        before ++ '(' :: between₁ ++ '(' :: between₂ ++ ')' :: between₃ ++ ')' :: after) ↔
      ['(', '(', ')', ')'].Sublist string.toList := by
  constructor
  · rintro ⟨before, between₁, between₂, between₃, after, he⟩
    rw [he]
    apply cons_sublist_split.mpr
    refine ⟨before, between₁ ++ '(' :: (between₂ ++ ')' :: (between₃ ++ ')' :: after)), ?_, ?_⟩
    · simp only [List.append_assoc, List.cons_append]
    apply cons_sublist_split.mpr
    refine ⟨between₁, between₂ ++ ')' :: (between₃ ++ ')' :: after), rfl, ?_⟩
    apply cons_sublist_split.mpr
    refine ⟨between₂, between₃ ++ ')' :: after, rfl, ?_⟩
    apply cons_sublist_split.mpr
    exact ⟨between₃, after, rfl, List.nil_sublist _⟩
  · intro h
    obtain ⟨before, tail₁, h₁, h⟩ := cons_sublist_split.mp h
    obtain ⟨between₁, tail₂, h₂, h⟩ := cons_sublist_split.mp h
    obtain ⟨between₂, tail₃, h₃, h⟩ := cons_sublist_split.mp h
    obtain ⟨between₃, after, h₄, _⟩ := cons_sublist_split.mp h
    refine ⟨before, between₁, between₂, between₃, after, ?_⟩
    rw [h₁, h₂, h₃, h₄]
    simp only [List.append_assoc, List.cons_append]

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string := by
  intro _
  unfold Spec.postcondition implementation
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨a, t1, h1, h⟩ := cons_sublist_split.mp h
    obtain ⟨b, t2, h2, h⟩ := cons_sublist_split.mp h
    obtain ⟨c, t3, h3, h⟩ := cons_sublist_split.mp h
    obtain ⟨d, e, h4, _⟩ := cons_sublist_split.mp h
    refine ⟨a, b, c, d, e, ?_⟩
    rw [h1, h2, h3, h4]
    simp only [List.append_assoc, List.cons_append]
  · rintro ⟨a, b, c, d, e, he⟩
    rw [he]
    apply cons_sublist_split.mpr
    refine ⟨a, b ++ '(' :: (c ++ ')' :: (d ++ ')' :: e)), ?_, ?_⟩
    · simp only [List.append_assoc, List.cons_append]
    apply cons_sublist_split.mpr
    refine ⟨b, c ++ ')' :: (d ++ ')' :: e), rfl, ?_⟩
    apply cons_sublist_split.mpr
    refine ⟨c, d ++ ')' :: e, rfl, ?_⟩
    apply cons_sublist_split.mpr
    exact ⟨d, e, rfl, List.nil_sublist _⟩

end Proof

end P132
