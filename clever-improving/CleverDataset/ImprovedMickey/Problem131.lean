import CleverImports

/-
Function: def digits(n: int) -> int

Given a positive integer n, return the product of the odd digits.
Return 0 if all digits are even.
-/

namespace P131

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  0 < n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  let oddDigits :=
    (Nat.toDigits 10 n).map (fun c => c.toNat - '0'.toNat) |>.filter (fun d => d % 2 = 1)
  result = if oddDigits.isEmpty then 0 else oddDigits.prod

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n : Nat) : Nat :=
  let oddDigits :=
    ((Nat.toDigits 10 n).map (fun c => c.toNat - '0'.toNat)).filter (fun d => d % 2 = 1)
  if oddDigits.isEmpty then 0 else oddDigits.prod

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n := by
  intro _
  rfl

end Proof

end P131
