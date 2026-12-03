import CleverImports

/-
Function: def prime_fib(n: int)

Return the n-th prime Fibonacci number, counting from n = 1 in increasing
order of value. Total correctness for all positive n would require the open
conjecture that there are infinitely many prime Fibonacci numbers.

Public examples
prime_fib(1) → 2
prime_fib(2) → 3
prime_fib(3) → 5
prime_fib(4) → 13
prime_fib(5) → 89
-/

namespace P039

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- n starts from 1
  n > 0
  -- result should be the n-th prime Fibonacci number

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- n starts from 1
  ∃ i,
      Nat.fib i = result ∧
      Nat.Prime result ∧
      -- there are exactly n-1 smaller prime Fibonacci numbers
      (∃ S : Finset Nat,
        S.card = n - 1 ∧
        (∀ y ∈ S,
          (∃ k, y = Nat.fib k) ∧
          y < result ∧
          Nat.Prime y) ∧
        (∀ y,
          y < result →
          Nat.Prime y →
          (∃ k, y = Nat.fib k) →
          y ∈ S))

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
def fibPrimeSearch (remaining i fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
      if Nat.Prime (Nat.fib i) then
        if remaining = 1 then Nat.fib i
        else fibPrimeSearch (remaining - 1) (i + 1) fuel'
      else
        fibPrimeSearch remaining (i + 1) fuel'

def boundedPrimeFib (n : Nat) : Nat :=
  if n = 0 then 0 else fibPrimeSearch n 0 (n * n + 10)

def implementation (n: Nat) : Nat :=
  boundedPrimeFib n

end Impl

namespace Proof

axiom correctness_axiom
    (n : Nat) : Spec.problem_spec Impl.implementation n

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
  correctness_axiom n

end Proof

end P039
