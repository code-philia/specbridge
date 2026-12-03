import CleverImports

/-
Function: def fib4(n: int)

The Fib4 number sequence is a sequence similar to the Fibbonacci sequnece that's defined as follows:
fib4(0) -> 0
fib4(1) -> 0
fib4(2) -> 2
fib4(3) -> 0
fib4(n) -> fib4(n-1) + fib4(n-2) + fib4(n-3) + fib4(n-4).
Please write a function to efficiently compute the n-th element of the fib4 number sequence.  Do not use recursion.

Public examples
fib4(5) → 4
fib4(6) → 8
fib4(7) → 14
-/

namespace P046

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- no input restriction
  True
  -- result should satisfy the Fib4 definition

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- no input restriction
  fibonacci_non_computable_4 n result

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
def implementation (n: Nat) : Nat :=
let step : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat :=
  fun s =>
    match s with
    | (a, b, c, d) => (b, c, d, a + b + c + d)
let state := Nat.iterate step n (0, 0, 2, 0)
match state with
| (a, _, _, _) => a

end Impl

namespace Proof

private def fib4_step : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat :=
  fun s => match s with | (a, b, c, d) => (b, c, d, a + b + c + d)

private lemma implementation_state (n : Nat) :
    ∃ f0 f1 f2 f3,
      fib4_step^[n] (0, 0, 2, 0) = (f0, f1, f2, f3) ∧
      fibonacci_non_computable_4 n f0 ∧
      fibonacci_non_computable_4 (n + 1) f1 ∧
      fibonacci_non_computable_4 (n + 2) f2 ∧
      fibonacci_non_computable_4 (n + 3) f3 := by
  induction n with
  | zero =>
      exact ⟨0, 0, 2, 0, rfl,
        fibonacci_non_computable_4.base0,
        fibonacci_non_computable_4.base1,
        fibonacci_non_computable_4.base2,
        fibonacci_non_computable_4.base3⟩
  | succ n ih =>
      obtain ⟨f0, f1, f2, f3, hstate, hf0, hf1, hf2, hf3⟩ := ih
      rw [Function.iterate_succ_apply', hstate]
      simp only [fib4_step]
      refine ⟨f1, f2, f3, f0 + f1 + f2 + f3, rfl, hf1, ?_, ?_, ?_⟩
      · have : n + 1 + 1 = n + 2 := by ring
        rw [this]
        exact hf2
      · have : n + 1 + 2 = n + 3 := by ring
        rw [this]
        exact hf3
      · have : n + 1 + 3 = n + 4 := by ring
        rw [this]
        exact fibonacci_non_computable_4.step n f0 f1 f2 f3 hf0 hf1 hf2 hf3

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  simp only
  have iter_eq : Nat.iterate
      (fun s => match s with | (a, b, c, d) => (b, c, d, a + b + c + d))
      n (0, 0, 2, 0) = fib4_step^[n] (0, 0, 2, 0) := by
    rfl
  rw [iter_eq]
  obtain ⟨f0, f1, f2, f3, hstate, hf0, hf1, hf2, hf3⟩ := implementation_state n
  rw [hstate]
  exact hf0

end Proof

end P046
