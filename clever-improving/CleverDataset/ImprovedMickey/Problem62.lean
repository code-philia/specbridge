import CleverImports

/-
Function: def derivative(xs: List Int) -> List Int

The list xs represents coefficients in ascending powers of x, starting with
the constant term. Return the coefficients of its derivative in the same order,
taking i * xs[i] for each index i from 1 to the last index. Preserve trailing
zero coefficients. An empty or constant polynomial gives an empty list.

Public examples
derivative([3, 1, 2, 4, 5]) → [1, 4, 12, 20]
derivative([1, 2, 3]) → [2, 6]
-/

namespace P062

def derivative_coeffs_aux : List Int → Int → List Int
  | [], _ => []
  | x :: xs, degree => degree * x :: derivative_coeffs_aux xs (degree + 1)

namespace Spec

-- Ground-truth specification

def precondition
    (xs : List Int) : Prop :=
  True

def postcondition
    (xs : List Int)
    (h_pre : precondition xs)
    (implementation :
      (xs : List Int) →
      (h_pre : precondition xs) →
      List Int)
    (result : List Int) : Prop :=
  result = derivative_coeffs_aux xs.tail 1

def problem_spec
    (implementation : List Int → List Int)
    (xs : List Int) : Prop :=
  ∀ h_pre : precondition xs,
    postcondition xs h_pre
      (fun xs _ => implementation xs)
      (implementation xs)

end Spec

namespace Impl

def implementation (xs : List Int) : List Int :=
  derivative_coeffs_aux xs.tail 1

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(xs: List Int)
: Spec.problem_spec Impl.implementation xs := by
  intro _
  rfl

end Proof

end P062
