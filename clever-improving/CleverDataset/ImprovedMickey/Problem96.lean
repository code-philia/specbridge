import CleverImports

/-
Function: def count_up_to(n : int) -> list[int]

Given a non-negative integer n, return all prime numbers strictly less
than n in increasing order, each once.
-/

namespace P096

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  True

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      List Nat)
    (result : List Nat) : Prop :=
  match n with
    | 0 => result = []
    | Nat.succ k =>
        (∀ i, i < result.length →
          Nat.Prime (result.get! i) ∧ result.get! i < Nat.succ k) ∧
        (∀ i : Nat, i < Nat.succ k → Nat.Prime i → i ∈ result)

def problem_spec
    (implementation : Nat → List Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n: Nat) : List Nat :=
  (List.range n).filter Nat.Prime

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:= by
  intro _
  unfold Spec.postcondition implementation
  cases n with
  | zero =>
    simp
  | succ n =>
    constructor
    · intro i hi
      set l := (List.range (n + 1)).filter Nat.Prime with hl_def
      have heq : l.get! i = l[i] := by
        simp only [List.get!_eq_getElem!]
        exact getElem!_pos l i hi
      rw [heq]
      have hmem : l[i] ∈ l := List.getElem_mem hi
      have hmem2 : l[i] ∈ (List.range (n + 1)).filter Nat.Prime := hl_def ▸ hmem
      rw [List.mem_filter] at hmem2
      simp at hmem2
      exact ⟨hmem2.2, hmem2.1⟩
    · intro i hi hprime
      rw [List.mem_filter]
      simp [List.mem_range.mpr hi, hprime]

end Proof

end P096
