import CleverImports

/-
Function: def split_words(txt)

If the input contains whitespace, split on whitespace. Otherwise, if it
contains commas, split on commas. Keep the non-empty fields in order and
return `(some fields, none)`. Otherwise count each occurrence of a
lowercase English letter at an odd zero-based alphabet position
(a = 0, b = 1, ..., z = 25) and return `(none, some count)`.
-/

namespace P129

def splitWordsSplitOn (text : String) (isSeparator : Char → Bool) : List String :=
  (text.split isSeparator).filter (fun word => !word.isEmpty)

def splitWordsOddLowercaseCount (text : String) : Nat :=
  (text.toList.filter (fun ch =>
    decide ('a' ≤ ch ∧ ch ≤ 'z' ∧ (ch.toNat - 'a'.toNat) % 2 = 1))).length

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
      Option (List String) × Option Nat)
    (result : Option (List String) × Option Nat) : Prop :=
  if text.toList.any Char.isWhitespace then
      result = (some (splitWordsSplitOn text Char.isWhitespace), none)
    else if text.contains ',' then
      result = (some (splitWordsSplitOn text (fun ch => ch == ',')), none)
    else
      result = (none, some (splitWordsOddLowercaseCount text))

def problem_spec
    (implementation : String → Option (List String) × Option Nat)
    (text : String) : Prop :=
  ∀ h_pre : precondition text,
    postcondition text h_pre
      (fun text _ => implementation text)
      (implementation text)

end Spec

namespace Impl

def implementation (text : String) : Option (List String) × Option Nat :=
  if text.toList.any Char.isWhitespace then
    (some (splitWordsSplitOn text Char.isWhitespace), none)
  else if text.contains ',' then
    (some (splitWordsSplitOn text (fun ch => ch == ',')), none)
  else (none, some (splitWordsOddLowercaseCount text))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(text: String)
: Spec.problem_spec Impl.implementation text := by
  intro _
  unfold Spec.postcondition implementation
  split_ifs <;> rfl

end Proof

end P129
