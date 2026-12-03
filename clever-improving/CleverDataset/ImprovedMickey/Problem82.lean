import CleverImports

/-
Function: def prime_length(s: str) -> bool

Write a function that takes a string and returns True if the string
length is a prime number or False otherwise
-/

namespace P082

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
      Bool)
    (result : Bool) : Prop :=
  let is_prime (n : Nat) : Prop :=
    2 ≤ n ∧ ¬ (∃ k, 2 ≤ k ∧ k < n ∧ n % k = 0)
  result = true ↔ is_prime s.length

def problem_spec
    (implementation : String → Bool)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s: String) : Bool :=
Nat.Prime s.length


end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  simp only [Spec.postcondition, implementation, decide_eq_true_eq, Nat.prime_def_lt']
  simp only [not_exists, not_and, Nat.dvd_iff_mod_eq_zero]

end Proof

end P082
