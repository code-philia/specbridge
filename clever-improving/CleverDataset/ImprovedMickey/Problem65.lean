import CleverImports

/-
Function: def circular_shift(x: Int, shift: Int) -> String

Given nonnegative integers x and shift, rotate the decimal digits of x to the
right by shift positions and return them as a string, preserving any zeroes
moved to the front. If shift exceeds the digit count, reverse the digits instead.

Public examples
circular_shift(12, 1) → "21"
circular_shift(12, 2) → "12"
-/

namespace P065

namespace Spec

-- Ground-truth specification

def precondition
    (x : Nat)
    (shift : Nat) : Prop :=
  True

def postcondition
    (x : Nat)
    (shift : Nat)
    (h_pre : precondition x shift)
    (implementation :
      (x : Nat) →
      (shift : Nat) →
      (h_pre : precondition x shift) →
      String)
    (result : String) : Prop :=
  let x_str := Nat.repr x
  if x_str.length < shift then
    result = String.mk x_str.toList.reverse
  else
    result =
      x_str.drop (x_str.length - shift) ++
      x_str.take (x_str.length - shift)

def problem_spec
    (implementation : Nat → Nat → String)
    (x : Nat)
    (shift : Nat) : Prop :=
  ∀ h_pre : precondition x shift,
    postcondition x shift h_pre
      (fun x shift _ => implementation x shift)
      (implementation x shift)

end Spec

namespace Impl

def implementation (x shift: Nat) : String :=
let x_str := Nat.repr x
let n := x_str.length
if n < shift then
  String.mk x_str.toList.reverse
else
  x_str.drop (n - shift) ++ x_str.take (n - shift)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x shift: Nat)
: Spec.problem_spec Impl.implementation x shift
:= by
  intro _
  unfold Spec.postcondition implementation
  dsimp only
  split_ifs <;> rfl

end Proof

end P065
