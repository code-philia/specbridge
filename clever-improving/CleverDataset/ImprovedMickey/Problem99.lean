import CleverImports

/-
Function: def closest_integer(s : String) -> Option Int

Create a function that takes a value (string) representing a number
and returns the closest integer to it. If the number is equidistant
from two integers, round it away from zero. For example, "14.5" rounds
to 15 and "-14.5" to -15.

The input format is an optional leading minus sign followed by decimal
digits with at most one decimal point. At least one ASCII digit is required.
Return `some` of the rounded integer for this format and `none` otherwise.
-/

namespace P099

def closestIntegerDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  let z := '0'.toNat
  let nine := '9'.toNat
  if n < z ∨ n > nine then none else some (n - z)

def closestIntegerParseAux : List Char → Nat → Nat → Nat → Bool → Bool → Option (Nat × Nat × Nat)
  | [], intPart, fracPart, fracLen, _seenDot, hasDigit =>
      if hasDigit then some (intPart, fracPart, fracLen) else none
  | c :: cs, intPart, fracPart, fracLen, seenDot, hasDigit =>
      if c = '.' then
        if seenDot then
          none
        else
          closestIntegerParseAux cs intPart fracPart fracLen true hasDigit
      else
        match closestIntegerDigit? c with
        | none => none
        | some d =>
            if seenDot then
              closestIntegerParseAux cs intPart (fracPart * 10 + d) (fracLen + 1) seenDot true
            else
              closestIntegerParseAux cs (intPart * 10 + d) fracPart fracLen seenDot true

def closestIntegerRoundMagnitude (intPart fracPart fracLen : Nat) : Nat :=
  let denom := 10 ^ fracLen
  if 2 * fracPart < denom then intPart else intPart + 1

def closestIntegerReference (s : String) : Option Int :=
  match s.data with
  | [] => none
  | '-' :: rest =>
      match closestIntegerParseAux rest 0 0 0 false false with
      | none => none
      | some (intPart, fracPart, fracLen) =>
          some (-(Int.ofNat (closestIntegerRoundMagnitude intPart fracPart fracLen)))
  | chars =>
      match closestIntegerParseAux chars 0 0 0 false false with
      | none => none
      | some (intPart, fracPart, fracLen) =>
          some (Int.ofNat (closestIntegerRoundMagnitude intPart fracPart fracLen))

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
      Option Int)
    (result : Option Int) : Prop :=
  result = closestIntegerReference s

def problem_spec
    (implementation : String → Option Int)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s: String) : Option Int :=
closestIntegerReference s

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

end P099
