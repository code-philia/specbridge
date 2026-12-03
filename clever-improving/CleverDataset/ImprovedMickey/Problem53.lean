import CleverImports

/-
Function: def add(x: Int, y: Int) -> Int

Add two numbers x and y

Public examples
add(2, 3) → 5
add(5, 7) → 12
-/

namespace P053

namespace Spec

-- Ground-truth specification

def precondition
    (x y : Int) : Prop :=
  -- spec
  True

def postcondition
    (x y : Int)
    (h_pre : precondition x y)
    (implementation :
      (x y : Int) →
      (h_pre : precondition x y) →
      Int)
    (result : Int) : Prop :=
  -- spec
  result - x - y = 0

def problem_spec
    (implementation : Int → Int → Int)
    (x y : Int) : Prop :=
  ∀ h_pre : precondition x y,
    postcondition x y h_pre
      (fun x y _ => implementation x y)
      (implementation x y)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (x y: Int) : Int :=
x + y

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x y: Int)
: Spec.problem_spec Impl.implementation x y  :=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  ring

end Proof

end P053
