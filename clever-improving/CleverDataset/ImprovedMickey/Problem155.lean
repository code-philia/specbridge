import CleverImports

/-
Function: def even_odd_count(num: int) -> Tuple[int, int]

Given an integer, return a pair containing the count of even decimal
digits followed by the count of odd decimal digits. Ignore the minus
sign. Zero is a single even digit.
-/

namespace P155

def evenOddDigitCountAux : Nat → Nat → Int × Int
  | 0, _ => (0, 0)
  | fuel + 1, n =>
      if n = 0 then
        (0, 0)
      else
        let counts := evenOddDigitCountAux fuel (n / 10)
        if n % 2 = 0 then
          (counts.1 + 1, counts.2)
        else
          (counts.1, counts.2 + 1)

def evenOddDigitCount (n : Nat) : Int × Int :=
  if n = 0 then (1, 0) else evenOddDigitCountAux n n

namespace Spec

-- Ground-truth specification

def precondition
    (num : Int) : Prop :=
  True

def postcondition
    (num : Int)
    (h_pre : precondition num)
    (implementation :
      (num : Int) →
      (h_pre : precondition num) →
      Int × Int)
    (result : Int × Int) : Prop :=
  result = evenOddDigitCount num.natAbs

def problem_spec
    (implementation : Int → Int × Int)
    (num : Int) : Prop :=
  ∀ h_pre : precondition num,
    postcondition num h_pre
      (fun num _ => implementation num)
      (implementation num)

end Spec

namespace Impl

def implementation (num : Int) : Int × Int := evenOddDigitCount num.natAbs

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(num: Int)
: Spec.problem_spec Impl.implementation num := by
  intro _
  rfl

end Proof

end P155
