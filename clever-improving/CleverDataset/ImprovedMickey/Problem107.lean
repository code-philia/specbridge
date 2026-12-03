import CleverImports

/-
Function: def even_odd_palindrome(n: nat) -> (nat, nat)

Given a positive integer n, return a tuple that has the number of even and odd
integer palindromes that fall within the range(1, n), inclusive.
-/

namespace P107

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  n > 0

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat × Nat)
    (result : Nat × Nat) : Prop :=
  let isPalindrome (k : Nat) : Prop :=
    List.Palindrome (Nat.digits 10 k)
  result.1 = ((Finset.Icc 1 n).filter (fun k => Even k ∧ isPalindrome k)).card ∧
  result.2 = ((Finset.Icc 1 n).filter (fun k => Odd k ∧ isPalindrome k)).card

def problem_spec
    (implementation : Nat → Nat × Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n : Nat) : Nat × Nat :=
  (((Finset.Icc 1 n).filter (fun k => Even k ∧ List.Palindrome (Nat.digits 10 k))).card,
   ((Finset.Icc 1 n).filter (fun k => Odd k ∧ List.Palindrome (Nat.digits 10 k))).card)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:= by
  intro _
  exact ⟨rfl, rfl⟩

end Proof

end P107
