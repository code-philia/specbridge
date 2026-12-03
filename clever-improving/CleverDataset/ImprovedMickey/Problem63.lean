import CleverImports

/-
Function: def fibfib(n: int)

The FibFib sequence starts with fibfib(0) = 0, fibfib(1) = 0, and fibfib(2) = 1.
Each subsequent term is the sum of the preceding three. Compute the n-th term
efficiently. The functional specification checks the sequence values only.

Public examples
fibfib(1) → 0
fibfib(5) → 4
fibfib(8) → 24
-/

namespace P063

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
      Nat)
    (result : Nat) : Prop :=
  ∃ fibfib : Nat → Nat,
      fibfib 0 = 0 ∧
      fibfib 1 = 0 ∧
      fibfib 2 = 1 ∧
      (∀ k : Nat,
        fibfib (k + 3) = fibfib (k + 2) + fibfib (k + 1) + fibfib k) ∧
      result = fibfib n

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def sequence : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => sequence (n + 2) + sequence (n + 1) + sequence n

def fibfibAux : Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _ => a
  | k + 1, a, b, c => fibfibAux k b c (a + b + c)

def implementation (n : Nat) : Nat :=
  fibfibAux n 0 0 1

private lemma fibfibAux_eq (n m : Nat) :
    fibfibAux n (sequence m) (sequence (m + 1)) (sequence (m + 2)) =
      sequence (m + n) := by
  induction n generalizing m with
  | zero => simp [fibfibAux]
  | succ n ih =>
    rw [fibfibAux]
    have hs : sequence m + sequence (m + 1) + sequence (m + 2) =
        sequence (m + 3) := by rw [sequence]; omega
    rw [hs]
    simpa only [show m + 1 + 1 = m + 2 by omega,
      show m + 1 + 2 = m + 3 by omega,
      show m + 1 + n = m + (n + 1) by omega] using ih (m + 1)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:= by
  intro _
  refine ⟨Impl.sequence, rfl, rfl, rfl, fun k => rfl, ?_⟩
  simpa only [implementation, Impl.sequence, Nat.zero_add] using fibfibAux_eq n 0

end Proof

end P063
