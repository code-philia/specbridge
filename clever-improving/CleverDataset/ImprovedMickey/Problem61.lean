import CleverImports

/-
Function: def correct_bracketing(brackets: str) -> Bool

The input consists only of "(" and ")". Return True exactly when the parentheses
are properly balanced. No prefix may contain more closing than opening parentheses,
and the totals must be equal.

Public examples
correct_bracketing("(") → False
correct_bracketing("()") → True
correct_bracketing("(()())") → True
correct_bracketing(")(()") → False
-/

namespace P061

namespace Spec

-- Ground-truth specification

def precondition
    (brackets : String) : Prop :=
  -- spec
  brackets.data.all (fun c => c = '(' ∨ c = ')')

def postcondition
    (brackets : String)
    (h_pre : precondition brackets)
    (implementation :
      (brackets : String) →
      (h_pre : precondition brackets) →
      Bool)
    (result : Bool) : Prop :=
  -- spec
  result ↔ balanced_paren_non_computable brackets '(' ')'

def problem_spec
    (implementation : String → Bool)
    (brackets : String) : Prop :=
  ∀ h_pre : precondition brackets,
    postcondition brackets h_pre
      (fun brackets _ => implementation brackets)
      (implementation brackets)

end Spec

namespace Impl

def implementation (paren_string: String) : Bool :=
  let rec go : List Char → Nat → Bool
    | [], n => n == 0
    | c :: cs, n =>
        if c = '(' then
          go cs (n + 1)
        else if c = ')' then
          match n with
          | 0 => false
          | n' + 1 => go cs n'
        else
          false
  go paren_string.data 0

-- '\x28' = '(', '\x29' = ')'

-- Key helper: characterize go in terms of counts
-- go cs n = true iff:
--   (a) all chars in cs are '(' or ')'
--   (b) for all prefixes, count ')' ≤ count '(' + n
--   (c) count '(' + n = count ')'
private lemma go_iff (cs : List Char) (n : Nat) :
    implementation.go cs n = true ↔
    (cs.all (fun c => c = '\x28' ∨ c = '\x29') = true) ∧
    (∀ i, i ≤ cs.length → (cs.take i).count '\x29' ≤ (cs.take i).count '\x28' + n) ∧
    (cs.count '\x28' + n = cs.count '\x29') := by
  induction cs generalizing n with
  | nil =>
    simp [implementation.go, List.all, List.count]
  | cons c cs ih =>
    by_cases hc1 : c = '\x28'
    · -- c = '('
      subst hc1
      have hgo : implementation.go ('\x28' :: cs) n = implementation.go cs (n + 1) := by
        simp [implementation.go]
      rw [hgo, ih]
      simp only [List.all_cons, List.count_cons, List.length_cons,
                 show ('\x28' == '\x28') = true from rfl,
                 show ('\x28' == '\x29') = false from rfl,
                 ite_true, Bool.false_eq_true, if_false,
                 show (True ∨ '\x28' = '\x29') = True from by simp]
      simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
      constructor
      · rintro ⟨hall, hpre, hcount⟩
        refine ⟨hall, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simp [List.take, List.count]
          | succ i =>
            simp only [List.take_succ_cons, List.count_cons,
                       show ('\x28' == '\x28') = true from rfl,
                       show ('\x28' == '\x29') = false from rfl,
                       ite_true, Bool.false_eq_true, if_false]
            have hi' : i ≤ cs.length := by omega
            have hle := hpre i hi'
            omega
        · omega
      · rintro ⟨hall, hpre, hcount⟩
        refine ⟨hall, ?_, ?_⟩
        · intro i hi
          have hi' : i + 1 ≤ cs.length + 1 := by omega
          have hle := hpre (i + 1) hi'
          simp only [List.take_succ_cons, List.count_cons,
                     show ('\x28' == '\x28') = true from rfl,
                     show ('\x28' == '\x29') = false from rfl,
                     ite_true, Bool.false_eq_true, if_false] at hle
          omega
        · have hlen := hpre (cs.length + 1) (le_refl _)
          simp only [List.take_succ_cons, List.take_length, List.count_cons,
                     show ('\x28' == '\x28') = true from rfl,
                     show ('\x28' == '\x29') = false from rfl,
                     ite_true, Bool.false_eq_true, if_false] at hlen
          omega
    · by_cases hc2 : c = '\x29'
      · -- c = ')'
        subst hc2
        cases n with
        | zero =>
          -- n = 0: go returns false
          simp only [implementation.go, if_neg (show '\x29' ≠ '\x28' from by decide)]
          simp only [show ('\x29' == '\x29') = true from rfl, ite_true]
          constructor
          · intro h; simp at h
          · rintro ⟨_, hpre, _⟩
            have h1 := hpre 1 (by simp)
            simp only [List.take, List.count_cons,
                       show ('\x29' == '\x28') = false from rfl,
                       show ('\x29' == '\x29') = true from rfl,
                       Bool.false_eq_true, if_false, ite_true,
                       List.count_nil] at h1
            omega
        | succ n' =>
          -- n = n'+1: go cs n'
          have hgo : implementation.go ('\x29' :: cs) (n' + 1) = implementation.go cs n' := by
            simp [implementation.go]
          rw [hgo, ih]
          simp only [List.all_cons, List.count_cons, List.length_cons,
                     show ('\x29' == '\x28') = false from rfl,
                     show ('\x29' == '\x29') = true from rfl,
                     ite_true, Bool.false_eq_true, if_false]
          simp only [Bool.and_eq_true, decide_eq_true_eq, or_true, true_and]
          constructor
          · rintro ⟨hall, hpre, hcount⟩
            refine ⟨hall, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simp [List.take, List.count]
              | succ i =>
                simp only [List.take_succ_cons, List.count_cons,
                           show ('\x29' == '\x28') = false from rfl,
                           show ('\x29' == '\x29') = true from rfl,
                           ite_true, Bool.false_eq_true, if_false]
                have hi' : i ≤ cs.length := by omega
                have hle := hpre i hi'
                omega
            · omega
          · rintro ⟨hall, hpre, hcount⟩
            refine ⟨hall, ?_, ?_⟩
            · intro i hi
              have hi' : i + 1 ≤ cs.length + 1 := by omega
              have hle := hpre (i + 1) hi'
              simp only [List.take_succ_cons, List.count_cons,
                         show ('\x29' == '\x28') = false from rfl,
                         show ('\x29' == '\x29') = true from rfl,
                         ite_true, Bool.false_eq_true, if_false] at hle
              omega
            · have hlen := hpre (cs.length + 1) (le_refl _)
              simp only [List.take_succ_cons, List.take_length, List.count_cons,
                         show ('\x29' == '\x28') = false from rfl,
                         show ('\x29' == '\x29') = true from rfl,
                         ite_true, Bool.false_eq_true, if_false] at hlen
              omega
      · -- c is neither '(' nor ')'
        simp only [implementation.go, if_neg hc1, if_neg hc2]
        constructor
        · intro h; simp at h
        · rintro ⟨hall, _, _⟩
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
          obtain ⟨hc, _⟩ := hall
          cases hc with
          | inl h => exact absurd h hc1
          | inr h => exact absurd h hc2

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(brackets: String)
: Spec.problem_spec Impl.implementation brackets := by
  intro h_pre
  unfold Spec.postcondition
  have h_all := h_pre
  simp only [balanced_paren_non_computable, implementation]
  rw [go_iff]
  simp only [show brackets.toList = brackets.data from rfl]
  constructor
  · rintro ⟨_, hpre, hcount⟩
    exact ⟨fun i hi => by have := hpre i hi; omega, by omega⟩
  · intro ⟨hpre, hcount⟩
    refine ⟨h_all, ?_, ?_⟩
    · intro i hi
      exact hpre i hi
    · have hlen := hpre (brackets.data.length) (le_refl _)
      simp only [List.take_length] at hlen
      omega

end Proof

end P061
