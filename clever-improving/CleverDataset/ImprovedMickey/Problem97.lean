import CleverImports

/-
Function: def multiply(a : Int, b : Int) -> Int

Complete the function that takes two integers and returns
the product of their least non-negative remainders modulo 10.
For non-negative inputs these remainders are the usual units digits.
-/

namespace P097

namespace Spec

-- Ground-truth specification

def precondition
    (a : Int)
    (b : Int) : Prop :=
  True

def postcondition
    (a : Int)
    (b : Int)
    (h_pre : precondition a b)
    (implementation :
      (a : Int) →
      (b : Int) →
      (h_pre : precondition a b) →
      Int)
    (result : Int) : Prop :=
  |result| ≤ 81 ∧
    result % 10 = (a * b) % 10 ∧
    ((b % 10) ≠ 0 → (result % (b % 10) = 0 ∧ (result / (b % 10)) % 100 = (a % 10))) ∧
    ((a % 10) ≠ 0 → (result % (a % 10) = 0 ∧ (result / (a % 10)) % 100 = (b % 10))) ∧
    ((a % 10 = 0) ∨ (b % 10 = 0) → result = 0)

def problem_spec
    (implementation : Int → Int → Int)
    (a : Int)
    (b : Int) : Prop :=
  ∀ h_pre : precondition a b,
    postcondition a b h_pre
      (fun a b _ => implementation a b)
      (implementation a b)

end Spec

namespace Impl

def implementation (a b: Int) : Int :=
  (a % 10) * (b % 10)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b: Int)
: Spec.problem_spec Impl.implementation a b
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- |result| ≤ 81
    have ha' : -9 ≤ a % 10 ∧ a % 10 ≤ 9 := by
      constructor <;> omega
    have hb' : -9 ≤ b % 10 ∧ b % 10 ≤ 9 := by
      constructor <;> omega
    rw [abs_le]
    constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]
  · -- result % 10 = (a * b) % 10
    rw [← Int.mul_emod]
  · -- b%10 ≠ 0 → result % (b%10) = 0 ∧ (result / (b%10)) % 100 = a%10
    intro hb
    constructor
    · -- a%10 * (b%10) % (b%10) = 0
      exact Int.mul_emod_left (a % 10) (b % 10)
    · -- a%10 * (b%10) / (b%10) % 100 = a%10
      rw [Int.mul_ediv_cancel _ hb]
      omega
  · -- a%10 ≠ 0 → result % (a%10) = 0 ∧ (result / (a%10)) % 100 = b%10
    intro ha
    constructor
    · -- a%10 * (b%10) % (a%10) = 0
      exact Int.mul_emod_right (a % 10) (b % 10)
    · -- a%10 * (b%10) / (a%10) % 100 = b%10
      rw [Int.mul_ediv_cancel_left _ ha]
      omega
  · -- a%10 = 0 ∨ b%10 = 0 → result = 0
    intro h
    cases h with
    | inl ha => simp [ha]
    | inr hb => simp [hb]

end Proof

end P097
