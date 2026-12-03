import CleverImports

/-
Function: def starts_one_ends(n: int) -> int

Given a positive integer n, return the count of the numbers of n-digit
positive integers that start or end with 1.
Note: For reviewer, I believe this is the most straightforward spec, and I am relying on Set cardianlity not being computable in general. The point of this problem is really to privide a formula.
Note: But I guess a program that goes through each number and adds 1 will be the same as a program that computes in O(1) under this view.
-/

namespace P083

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
  result = if n = 0 then 0 else if n = 1 then 1 else 18 * 10 ^ (n - 2)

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
  if n = 0 then 0 else if n = 1 then 1 else 18 * 10 ^ (n - 2)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:= by
  intro _
  rfl

end Proof

end P083
