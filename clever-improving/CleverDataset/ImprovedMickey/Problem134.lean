import CleverImports

/-
Function: def check_if_last_char_is_a_letter(txt: str) -> Bool

Create a function that returns True if the last character
of a given string is an alphabetical character and is not
a part of a word, and False otherwise.
The final token after splitting on literal spaces must consist of exactly
one English letter. An empty string or a trailing space returns false.
-/

namespace P134

namespace Spec

-- Ground-truth specification

def precondition
    (txt : String) : Prop :=
  True

def postcondition
    (txt : String)
    (h_pre : precondition txt)
    (implementation :
      (txt : String) →
      (h_pre : precondition txt) →
      Bool)
    (result : Bool) : Prop :=
  let lastTokenIsLetter :=
      match (txt.splitOn " ").reverse with
      | lastWord :: _ =>
          match lastWord.toList with
          | [c] => c.isAlpha
          | _ => false
      | [] => false
    result = lastTokenIsLetter

def problem_spec
    (implementation : String → Bool)
    (txt : String) : Prop :=
  ∀ h_pre : precondition txt,
    postcondition txt h_pre
      (fun txt _ => implementation txt)
      (implementation txt)

end Spec

namespace Impl

def implementation (txt : String) : Bool :=
  match (txt.splitOn " ").reverse with
  | lastWord :: _ =>
    match lastWord.toList with
    | [c] => c.isAlpha
    | _ => false
  | [] => false

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(txt: String)
: Spec.problem_spec Impl.implementation txt := by
  intro _
  rfl

end Proof

end P134
