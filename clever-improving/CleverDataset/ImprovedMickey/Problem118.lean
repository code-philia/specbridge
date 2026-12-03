import CleverImports

/-
Function: def get_closest_vowel(s : str) -> str

You are given a word. Your task is to find the closest vowel that stands between
two consonants from the right side of the word (case sensitive).
Look for a vowel immediately preceded and followed by a consonant and
return the rightmost such vowel in its original case. The first and last
letters cannot qualify. The input contains only English letters. If no
vowel qualifies, return the empty string.
-/

namespace P118

def closestVowel_isVowel (c : Char) : Bool :=
  c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u' ||
  c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U'

def closestVowel_isConsonant (c : Char) : Bool :=
  c.isAlpha && !(closestVowel_isVowel c)

def closestVowel_find? : List Char → Option Char
| a :: b :: c :: rest =>
  match closestVowel_find? (b :: c :: rest) with
  | some x => some x
  | none =>
    if closestVowel_isConsonant a && closestVowel_isVowel b && closestVowel_isConsonant c then
      some b
    else
      none
| _ => none

def closestVowel_reference (s : String) : String :=
  match closestVowel_find? s.data with
  | some c => String.mk [c]
  | none => ""

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  s.data.all (fun c => c.isAlpha)

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      String)
    (result : String) : Prop :=
  let chars := s.data
  let valid_middle (j : Nat) :=
    0 < j ∧ j + 1 < chars.length ∧
    closestVowel_isConsonant chars[j - 1]! ∧
    closestVowel_isVowel chars[j]! ∧
    closestVowel_isConsonant chars[j + 1]!
  (result = "" ↔ ¬ ∃ j : Nat, valid_middle j) ∧
  (result ≠ "" →
    ∃ j : Nat, valid_middle j ∧
      result = String.mk [chars[j]!] ∧
      ∀ j' : Nat, valid_middle j' → j' ≤ j)

def problem_spec
    (implementation : String → String)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s: String) : String :=
closestVowel_reference s

-- Helper: a valid triple at index i in list l
private def validTriple (l : List Char) (i : Nat) : Prop :=
  0 < i ∧ i + 1 < l.length ∧
  closestVowel_isConsonant l[i - 1]! ∧
  closestVowel_isVowel l[i]! ∧
  closestVowel_isConsonant l[i + 1]!

-- Shift a valid triple from tail to full list
private lemma validTriple_of_tail (a b c : Char) (rest : List Char) (i : Nat) (hi : 1 ≤ i) :
    validTriple (b :: c :: rest) i → validTriple (a :: b :: c :: rest) (i + 1) := by
  simp only [validTriple, List.length_cons]
  intro ⟨hpos, hlen, hca, hvb, hcc⟩
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · cases i with | zero => omega | succ k => simpa using hca
  · simpa using hvb
  · simpa using hcc

-- Shift a valid triple from full list to tail
private lemma validTriple_to_tail (a b c : Char) (rest : List Char) (i : Nat) (hi : 1 ≤ i) :
    validTriple (a :: b :: c :: rest) (i + 1) → validTriple (b :: c :: rest) i := by
  simp only [validTriple, List.length_cons]
  intro ⟨_, hlen, hca, hvb, hcc⟩
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · cases i with | zero => omega | succ k => simpa using hca
  · simpa using hvb
  · simpa using hcc

-- find? returns none implies no valid triple exists
private lemma find?_none_no_triple (l : List Char) :
    closestVowel_find? l = none → ∀ i, ¬ validTriple l i := by
  induction l with
  | nil => simp [closestVowel_find?, validTriple]
  | cons a t ih =>
    cases t with
    | nil => simp [closestVowel_find?, validTriple]
    | cons b t2 =>
      cases t2 with
      | nil =>
        simp [closestVowel_find?, validTriple]
        intro i; omega
      | cons c rest =>
        simp only [closestVowel_find?]
        intro h
        split at h
        · simp at h
        · rename_i hnone
          split at h
          · simp at h
          · rename_i hcond
            intro i hv
            cases i with
            | zero => simp [validTriple] at hv
            | succ i' =>
              cases i' with
              | zero =>
                simp only [validTriple] at hv
                obtain ⟨_, _, ha, hb, hc⟩ := hv
                simp at ha hb hc
                simp [ha, hb, hc] at hcond
              | succ i'' =>
                exact ih hnone (i'' + 1)
                  (validTriple_to_tail a b c rest (i'' + 1) (by omega) (by simpa using hv))

-- find? returns some x implies x is the char at the rightmost valid triple
private lemma find?_some_rightmost (l : List Char) (x : Char) :
    closestVowel_find? l = some x →
    ∃ i, validTriple l i ∧ l[i]! = x ∧ ∀ j, validTriple l j → j ≤ i := by
  induction l with
  | nil => simp [closestVowel_find?]
  | cons a t ih =>
    cases t with
    | nil => simp [closestVowel_find?]
    | cons b t2 =>
      cases t2 with
      | nil => simp [closestVowel_find?]
      | cons c rest =>
        simp only [closestVowel_find?]
        intro h
        rcases (closestVowel_find? (b :: c :: rest)).eq_none_or_eq_some with hnone | ⟨y, hsome⟩
        · -- tail returns none: check if a,b,c form a triple
          rw [hnone] at h
          simp at h
          obtain ⟨⟨⟨ha, hb⟩, hc⟩, hxb⟩ := h
          subst hxb
          refine ⟨1, ?_, by simp, ?_⟩
          · simp only [validTriple, List.length_cons]
            exact ⟨by omega, by omega, by simp [ha], by simp [hb], by simp [hc]⟩
          · intro j hj
            cases j with
            | zero => simp [validTriple] at hj
            | succ j' =>
              cases j' with
              | zero => omega
              | succ j'' =>
                exfalso
                exact find?_none_no_triple (b :: c :: rest) hnone (j'' + 1)
                  (validTriple_to_tail a b c rest (j'' + 1) (by omega) (by simpa using hj))
        · -- tail returns some y: use induction hypothesis
          rw [hsome] at h
          simp at h
          subst h
          obtain ⟨i, htriple, hchar, hmax⟩ := ih hsome
          refine ⟨i + 1, validTriple_of_tail a b c rest i (by
            cases i with
            | zero => simp [validTriple] at htriple
            | succ k => omega) htriple, ?_, ?_⟩
          · simpa using hchar
          · intro j hj
            cases j with
            | zero => simp [validTriple] at hj
            | succ j' =>
              cases j' with
              | zero => omega
              | succ j'' =>
                have hj_tail : validTriple (b :: c :: rest) (j'' + 1) :=
                  validTriple_to_tail a b c rest (j'' + 1) (by omega) (by simpa using hj)
                have := hmax (j'' + 1) hj_tail
                omega

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  unfold Spec.postcondition implementation closestVowel_reference
  constructor
  · -- result = "" ↔ ¬ ∃ j, valid_middle j
    constructor
    · intro hres
      intro ⟨j, hj⟩
      split at hres
      · rename_i x _
        have := congr_arg String.data hres
        simp at this
      · rename_i hnone
        exact find?_none_no_triple s.data hnone j hj
    · intro hno
      split
      · rename_i x hsome
        exfalso
        apply hno
        obtain ⟨i, htriple, _, _⟩ := find?_some_rightmost s.data x hsome
        exact ⟨i, htriple⟩
      · rfl
  · -- result ≠ "" → ∃ j, valid_middle j ∧ result = [chars[j]!] ∧ ∀ j', valid_middle j' → j' ≤ j
    intro hne
    split at hne
    · rename_i x hsome
      obtain ⟨i, htriple, hchar, hmax⟩ := find?_some_rightmost s.data x hsome
      refine ⟨i, htriple, ?_, hmax⟩
      rw [hchar]
    · exact absurd rfl hne

end Proof

end P118
