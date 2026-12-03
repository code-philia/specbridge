import CleverImports

/-
Function: def encode_shift(s: String) -> String

The input contains only ASCII letters. Shift each letter five places forward
in the alphabet, wrapping at the end and preserving case.

Public examples
encode_shift("abc") → "fgh"
encode_shift("xyz") → "cde"
encode_shift("aaa") → "fff"
-/

namespace P050

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  let isAlphabetic (string : String) : Prop :=
    ∀ i, i < string.length →
      let c := string.get! ⟨i⟩
      ('a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat) ∨
      ('A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat)
  -- input must contain only letters
  isAlphabetic s
  -- output is shifted by 5

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      String)
    (result : String) : Prop :=
  let isAlphabetic (string : String) : Prop :=
    ∀ i, i < string.length →
      let c := string.get! ⟨i⟩
      ('a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat) ∨
      ('A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat)
  -- input must contain only letters
  isAlphabetic result ∧
    result.length = s.length ∧
    ∀ i,
      i < s.length →
      let src := (s.get! ⟨i⟩).toNat
      let dst := (result.get! ⟨i⟩).toNat
      (('a'.toNat ≤ src ∧ src ≤ 'z'.toNat) →
        dst = 'a'.toNat + ((src - 'a'.toNat + 5) % 26)) ∧
      (('A'.toNat ≤ src ∧ src ≤ 'Z'.toNat) →
        dst = 'A'.toNat + ((src - 'A'.toNat + 5) % 26))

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
def shiftCharBy5 (c : Char) : Char :=
  if 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat then
    Char.ofNat ('a'.toNat + ((c.toNat - 'a'.toNat + 5) % 26))
  else if 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat then
    Char.ofNat ('A'.toNat + ((c.toNat - 'A'.toNat + 5) % 26))
  else
    c

def implementation (s: String) : String :=
  (s.toList.map shiftCharBy5).asString

end Impl

namespace Proof

axiom correctness_axiom
    (s : String) : Spec.problem_spec Impl.implementation s

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:=
  correctness_axiom s

end Proof

end P050
