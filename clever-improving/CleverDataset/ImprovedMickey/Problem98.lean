import CleverImports

/-
Function: def count_upper(s : String) -> Int

Given a string s, count occurrences of A, E, I, O, or U at even indices,
counting the first character as index 0.
-/

namespace P098

def countUpperEvenChars : List Char → Bool → Int
  | [], _ => 0
  | c :: cs, isEven =>
      (if isEven then
        if c ∈ ['A', 'E', 'I', 'O', 'U'] then 1 else 0
      else 0) + countUpperEvenChars cs (!isEven)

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
      Int)
    (result : Int) : Prop :=
  result = countUpperEvenChars s.toList true

def problem_spec
    (implementation : String → Int)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s : String) : Int :=
  countUpperEvenChars s.toList true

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

end P098
