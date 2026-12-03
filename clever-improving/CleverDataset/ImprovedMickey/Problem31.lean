import CleverImports

/-
Function: def is_prime(n)

Given a nonnegative integer, return True exactly when it is prime. In particular,
0 and 1 are not prime.

Public examples
is_prime(6) → False
is_prime(101) → True
is_prime(11) → True
is_prime(13441) → True
is_prime(61) → True
is_prime(4) → False
is_prime(1) → False
-/

namespace P031

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- no input restriction
  True
  -- result should exactly match the mathematical definition of prime

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Bool)
    (result : Bool) : Prop :=
  -- no input restriction
  result ↔
      (2 ≤ n ∧
       ¬ ∃ k, 2 ≤ k ∧ k < n ∧ n % k = 0)

def problem_spec
    (implementation : Nat → Bool)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
noncomputable def implementation (n: Nat): Bool :=
by
  classical
  exact decide (2 ≤ n ∧ ¬ ∃ k, 2 ≤ k ∧ k < n ∧ n % k = 0)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  classical
  simp [Spec.postcondition, Impl.implementation]

end Proof

end P031
