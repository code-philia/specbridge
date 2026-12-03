import CleverImports

/-
Function: def truncate_number(number: float) -> float

Given a positive number, return its fractional part by subtracting the largest integer
less than or equal to it. The result is in [0, 1), and a positive integer gives 0.
-/

namespace P002

namespace Spec

def precondition (number : Rat) : Prop :=
  number > 0

def postcondition
    (number : Rat)
    (h_pre : precondition number)
    (implementation :
      (number : Rat) →
      (h_pre : precondition number) →
      Rat)
    (result : Rat) : Prop :=
  0 ≤ result ∧ result < 1 ∧ number.floor + result = number

def problem_spec
    (implementation : Rat → Rat)
    (number : Rat) : Prop :=
  ∀ h_pre : precondition number,
    postcondition number h_pre
      (fun number _ => implementation number)
      (implementation number)

end Spec

namespace Impl

def implementation (number : Rat) : Rat :=
  number - number.floor

end Impl

namespace Proof

theorem correctness (number : Rat) :
    Spec.problem_spec Impl.implementation number := by
  intro h_pre
  change 0 ≤ number - number.floor ∧ number - number.floor < 1 ∧ _
  have hlo := Rat.floor_le number
  have hhi := Rat.lt_floor_add_one number
  push_cast at *
  constructor
  · linarith
  constructor
  · linarith
  · dsimp [Impl.implementation]
    ring

end Proof
end P002
