import CleverImports

/-
Function: def factorize(n: int) -> List[int]

Given an integer n of at least 2, return its prime factors in ascending order,
with multiplicity. The product of the returned factors must equal n.

Public examples
factorize(8) → [2, 2, 2]
factorize(25) → [5, 5]
factorize(70) → [2, 5, 7]
-/

namespace P025

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  2 ≤ n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      List Nat)
    (result : List Nat) : Prop :=
  result.prod = n ∧
    List.Sorted Nat.le result ∧
    result.all (fun i =>
      n % i = 0 ∧ Nat.Prime i)

def problem_spec
    (implementation : Nat → List Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n: Nat) : List Nat :=
  n.primeFactorsList

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  have hn : n ≠ 0 := by have : 2 ≤ n := h_pre; omega
  refine ⟨Nat.prod_primeFactorsList hn, Nat.primeFactorsList_sorted n, ?_⟩
  rw [List.all_eq_true]
  intro p hp
  simp only [decide_eq_true_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactorsList hp),
    Nat.prime_of_mem_primeFactorsList hp⟩

end Proof

end P025
