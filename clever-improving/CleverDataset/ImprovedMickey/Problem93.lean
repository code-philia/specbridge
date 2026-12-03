import CleverImports

/-
Function: def encode(s : str) -> str

Write a function that takes a message, and encodes in such a
way that first swaps the case of every letter, then replaces each vowel
(A, E, I, O, U in either case) with the letter two places later in the
English alphabet, keeping its new case. The input contains only English letters.
-/

namespace P093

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
  result.length = s.length ∧
    ∀ i, i < s.length →
      let c := s.data.get! i
      let c' := result.data.get! i
      match c with
      | 'a' | 'e' | 'i' | 'o' | 'u' | 'A' | 'E' | 'I' | 'O' | 'U' =>
        (c.isUpper → c'.val = c.toLower.val + 2) ∧
        (c.isLower → c'.val = c.toUpper.val + 2)
      | _ =>
        (c.isUpper → c' = c.toLower) ∧
        (c.isLower → c' = c.toUpper)

def problem_spec
    (implementation : String → String)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def encodeChar (c : Char) : Char :=
  match c with
  | 'a' => 'C'
  | 'e' => 'G'
  | 'i' => 'K'
  | 'o' => 'Q'
  | 'u' => 'W'
  | 'A' => 'c'
  | 'E' => 'g'
  | 'I' => 'k'
  | 'O' => 'q'
  | 'U' => 'w'
  | _ =>
    if c.isUpper then c.toLower
    else if c.isLower then c.toUpper
    else c

def implementation (s: String) : String :=
  (s.data.map encodeChar).asString

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  unfold Spec.postcondition
  have hc : ∀ c : Char,
      match c with
      | 'a' | 'e' | 'i' | 'o' | 'u' | 'A' | 'E' | 'I' | 'O' | 'U' =>
        (c.isUpper → (encodeChar c).val = c.toLower.val + 2) ∧
        (c.isLower → (encodeChar c).val = c.toUpper.val + 2)
      | _ =>
        (c.isUpper → encodeChar c = c.toLower) ∧
        (c.isLower → encodeChar c = c.toUpper) := by
    intro c
    split <;> try decide
    by_cases hu : c.isUpper
    · have hl : ¬ c.isLower := by
        intro hl
        simp [Char.isUpper, Char.isLower] at hu hl
        change 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 at hu
        change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 at hl
        omega
      simp_all [encodeChar]
    · simp_all [encodeChar]
  refine ⟨by simp [implementation], ?_⟩
  intro i hi
  have hil : i < s.data.length := hi
  have hinput : s.data.get! i = s.data[i] := by
    simp [List.get!_eq_getElem!, List.getElem?_eq_getElem hil]
  have houtput : (implementation s).data.get! i = encodeChar s.data[i] := by
    simp [implementation, List.asString, List.get!_eq_getElem!,
      List.getElem?_eq_getElem hil]
  dsimp only
  rw [hinput, houtput]
  exact hc s.data[i]

end Proof

end P093
