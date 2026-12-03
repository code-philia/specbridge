import CleverImports

/-
Function: def get_odd_collatz (n: int) -> List[int]

Start the Collatz sequence at n. Halve an even term and replace an odd
term x by 3*x + 1. In the Improved version, consider the initial term
and the next n terms. Return the distinct odd values in this prefix in
increasing order. Here n is a non-negative integer. For n = 1 the
result is [1].
-/

namespace P123

def collatz_next (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

inductive collatz_reachable (start : Nat) : Nat → Prop where
  | refl : collatz_reachable start start
  | step {m : Nat} :
      collatz_reachable start m →
      m ≠ 1 →
      collatz_reachable start (collatz_next m)

def collatz_step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else x * 3 + 1

def collatz_prefix (n : Nat) : List Nat := (List.range (n + 1)).map (fun k => Nat.iterate collatz_step k n)

def odd_collatz_prefix (n : Nat) : List Nat :=
  let values := collatz_prefix n
  let bound := values.foldl Nat.max 0
  (List.range (bound + 1)).filter (fun m => decide (Odd m ∧ m ∈ values))

namespace Spec

-- Ground-truth specification

def precondition (n : Nat) : Prop := True

def postcondition (n : Nat) (h_pre : precondition n)
    (implementation : (n : Nat) → (h_pre : precondition n) → List Nat)
    (result : List Nat) : Prop :=
  result = odd_collatz_prefix n ∧ result.Sorted (· < ·) ∧
  ∀ m, m ∈ result ↔ Odd m ∧ m ∈ collatz_prefix n

def problem_spec
    (implementation : Nat → List Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n : Nat) : List Nat := odd_collatz_prefix n

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n := by
  intro _
  unfold Spec.postcondition implementation
  refine ⟨rfl, ?_, ?_⟩
  · unfold odd_collatz_prefix
    apply List.Sorted.filter
    exact List.sorted_lt_range _
  · intro m
    unfold odd_collatz_prefix
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · rintro ⟨ho, hm⟩
      refine ⟨?_, ho, hm⟩
      have hle : m ≤ (collatz_prefix n).foldl Nat.max 0 := by
        cases hmax : (collatz_prefix n).max? with
        | none =>
          simp only [List.max?_eq_none_iff] at hmax
          simp [hmax] at hm
        | some v =>
          rw [List.foldl_max]
          have hv : m ≤ (collatz_prefix n).max?.getD 0 := by
            simp only [hmax, Option.getD_some]
            rw [List.max?_eq_some_iff] at hmax
            exact hmax.2 m hm
          exact le_trans hv (Nat.le_max_right _ _)
      omega

end Proof

end P123
