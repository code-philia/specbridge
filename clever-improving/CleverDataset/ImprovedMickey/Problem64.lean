import CleverImports

/-
Function: def remove_vowels(string: str) -> Nat

Count occurrences of a, e, i, o, and u in an ASCII-letter string, regardless
of case. Also count y or Y if it is the final character. An empty string
has zero vowels.

Public examples
remove_vowels("abcde") → 2
remove_vowels("ACEDY") → 3
-/

namespace P064

def remove_vowels_is_vowel (c : Char) : Bool :=
  c = 'a' || c = 'e' || c = 'i' || c = 'o' || c = 'u' ||
  c = 'A' || c = 'E' || c = 'I' || c = 'O' || c = 'U'

def remove_vowels_count : List Char → Nat
  | [] => 0
  | [c] =>
      if remove_vowels_is_vowel c || c = 'y' || c = 'Y' then 1 else 0
  | c :: d :: cs =>
      (if remove_vowels_is_vowel c then 1 else 0) +
        remove_vowels_count (d :: cs)

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  string.data.all (fun c => c.isAlpha)

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Nat)
    (result : Nat) : Prop :=
  result = remove_vowels_count string.data

def problem_spec
    (implementation : String → Nat)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

def implementation (string : String) : Nat :=
  remove_vowels_count string.data

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  rfl

end Proof

end P064
