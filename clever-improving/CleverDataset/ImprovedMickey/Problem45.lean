import CleverImports

/-
Function: def triangle_area(a: float, h: float) -> float

Given a base length and its corresponding height, return half their product.

Public examples
triangle_area(5, 3) → 7.5
triangle_area(8, 2) → 8.0
-/

namespace P045

namespace Spec

-- Ground-truth specification

def precondition
    (a h : Rat) : Prop :=
  True

def postcondition
    (a h : Rat)
    (h_pre : precondition a h)
    (implementation :
      (a h : Rat) →
      (h_pre : precondition a h) →
      Rat)
    (result : Rat) : Prop :=
  2 * result = a * h

def problem_spec
    (implementation : Rat → Rat → Rat)
    (a h : Rat) : Prop :=
  ∀ h_pre : precondition a h,
    postcondition a h h_pre
      (fun a h _ => implementation a h)
      (implementation a h)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (a h: Rat) : Rat :=
(a * h) / 2

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a h : Rat)
: Spec.problem_spec Impl.implementation a h
:=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  ring

end Proof

end P045
