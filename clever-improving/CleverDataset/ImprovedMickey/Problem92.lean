import CleverImports

/-
Function: def any_int(a: float, b: float, c: float) -> bool

Create a function that takes 3 numbers.
Returns true if one of the numbers is equal to the sum of the other two, and all three rational input values are mathematical integers.
Returns false in any other cases.
-/

namespace P092

namespace Spec

-- Ground-truth specification

def precondition
    (a : Rat)
    (b : Rat)
    (c : Rat) : Prop :=
  True

def postcondition
    (a : Rat)
    (b : Rat)
    (c : Rat)
    (h_pre : precondition a b c)
    (implementation :
      (a : Rat) →
      (b : Rat) →
      (c : Rat) →
      (h_pre : precondition a b c) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      a.den = 1 ∧ b.den = 1 ∧ c.den = 1 ∧
        (a + b = c ∨ a + c = b ∨ b + c = a)

def problem_spec
    (implementation : Rat → Rat → Rat → Bool)
    (a : Rat)
    (b : Rat)
    (c : Rat) : Prop :=
  ∀ h_pre : precondition a b c,
    postcondition a b c h_pre
      (fun a b c _ => implementation a b c)
      (implementation a b c)

end Spec

namespace Impl

def implementation (a: Rat) (b: Rat) (c: Rat) : Bool :=
  decide (a.den = 1 ∧ b.den = 1 ∧ c.den = 1 ∧
    (a + b = c ∨ a + c = b ∨ b + c = a))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a: Rat) (b: Rat) (c: Rat)
: Spec.problem_spec Impl.implementation a b c
:= by
  intro _
  simp [Spec.postcondition, implementation]

end Proof

end P092
