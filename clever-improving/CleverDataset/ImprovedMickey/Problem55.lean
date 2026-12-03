import CleverImports

/-
Function: def fib(n: int) -> int

Given a nonnegative integer n, return the n-th Fibonacci number with
F(0) = 0, F(1) = 1, and F(n + 2) = F(n + 1) + F(n).

Public examples
fib(10) → 55
fib(1) → 1
fib(8) → 21
-/

namespace P055

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- spec
  True

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- spec
  fibonacci_non_computable n result

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => implementation n + implementation (n + 1)

end Impl

namespace Proof

private lemma impl_fib : ∀ n, fibonacci_non_computable n (Impl.implementation n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => exact fibonacci_non_computable.base0
      | 1 => exact fibonacci_non_computable.base1
      | n + 2 =>
          simp [Impl.implementation]
          exact fibonacci_non_computable.step n
            (Impl.implementation n)
            (Impl.implementation (n + 1))
            (ih n (by omega))
            (ih (n + 1) (by omega))

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  exact impl_fib n

end Proof

end P055
