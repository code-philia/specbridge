import CleverImports

/-
Function: def is_bored(s: str) -> int

You'll be given a string of words, and your task is to count the number
of boredoms. A boredom is a sentence that starts with the word "I".
Sentences are delimited by '.', '?' or '!'. In the Improved version,
count a fragment when its first two characters are exactly "I " or " I".
-/

namespace P091

def isBoredSentence (sentence : String) : Bool :=
  sentence.startsWith "I " || sentence.startsWith " I"

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  True

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      Nat)
    (result : Nat) : Prop :=
  result =
      ((s.split (fun c => c == '.' || c == '?' || c == '!')).filter
        (fun sentence => isBoredSentence sentence)).length

def problem_spec
    (implementation : String → Nat)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s : String) : Nat :=
  ((s.split (fun c => c == '.' || c == '?' || c == '!')).filter isBoredSentence).length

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

end P091
