import CleverImports

/-
Function: def modp(n: Nat, p: Nat) -> Nat

For a nonnegative integer n and a positive modulus p, return the remainder
of 2^n modulo p. Take care with large exponents.

Public examples
modp(3, 5) → 3
modp(1101, 101) → 2
modp(100, 101) → 1
-/

namespace P049

namespace Spec

-- Ground-truth specification

def precondition
    (n p : Nat) : Prop :=
  -- modulus must be positive
  0 < p
  -- result is 2^n modulo p

def postcondition
    (n p : Nat)
    (h_pre : precondition n p)
    (implementation :
      (n p : Nat) →
      (h_pre : precondition n p) →
      Nat)
    (result : Nat) : Prop :=
  -- modulus must be positive
  result < p ∧
    ∃ k : Nat,
      p * k + result = Nat.pow 2 n

def problem_spec
    (implementation : Nat → Nat → Nat)
    (n p : Nat) : Prop :=
  ∀ h_pre : precondition n p,
    postcondition n p h_pre
      (fun n p _ => implementation n p)
      (implementation n p)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n p: Nat) : Nat :=
Nat.pow 2 n % p

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n p: Nat)
: Spec.problem_spec Impl.implementation n p
:=
by
  intro h_pre
  constructor
  · exact Nat.mod_lt _ h_pre
  · exact ⟨Nat.pow 2 n / p, by
      have h := Nat.div_add_mod (Nat.pow 2 n) p
      unfold Impl.implementation
      exact h⟩

end Proof

end P049
