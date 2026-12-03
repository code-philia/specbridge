import CleverImports

/-
Function: def fix_spaces(text: str) -> str

In a string, replace each run of one or two literal spaces with the same
number of underscores. Replace each run of three or more spaces with a
single hyphen. The same rules apply at the start and end of the string.
Leave all other characters unchanged.
-/

namespace P140

def fix_spaces_flush (count : Nat) : List Char :=
  if count = 0 then
    []
  else if count ≤ 2 then
    List.replicate count '_'
  else
    ['-']

def fix_spaces_chars : List Char → Nat → List Char
  | [], count => fix_spaces_flush count
  | ch :: rest, count =>
      if ch = ' ' then
        fix_spaces_chars rest (count + 1)
      else
        fix_spaces_flush count ++ ch :: fix_spaces_chars rest 0

namespace Spec

-- Ground-truth specification

def precondition
    (text : String) : Prop :=
  True

def postcondition
    (text : String)
    (h_pre : precondition text)
    (implementation :
      (text : String) →
      (h_pre : precondition text) →
      String)
    (result : String) : Prop :=
  result = String.mk (fix_spaces_chars text.toList 0)

def problem_spec
    (implementation : String → String)
    (text : String) : Prop :=
  ∀ h_pre : precondition text,
    postcondition text h_pre
      (fun text _ => implementation text)
      (implementation text)

end Spec

namespace Impl

def implementation (text : String) : String := String.mk (fix_spaces_chars text.toList 0)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(text: String)
: Spec.problem_spec Impl.implementation text := by
  intro _
  rfl

end Proof

end P140
