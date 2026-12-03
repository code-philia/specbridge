import CleverImports

/-
Function: def greatest_common_divisor(a: int, b: int) -> int

Return a greatest common divisor of two integers a and b.
-/

namespace P013

namespace Spec

-- Ground-truth specification

def precondition
    (a b : Int) : Prop :=
  -- spec
  True   -- 输入无限制，任意整数均可

def postcondition
    (a b : Int)
    (h_pre : precondition a b)
    (implementation :
      (a b : Int) →
      (h_pre : precondition a b) →
      Int)
    (result : Int) : Prop :=
  result = (Int.gcd a b : Int)

-- The executable equality expresses the same nonnegative greatest divisor.
theorem gcd_eq_iff_divisors (a b result : Int) :
    result = (Int.gcd a b : Int) ↔
      (result ∣ a) ∧ (result ∣ b) ∧ result ≥ 0 ∧
      (∀ d : Int, d ∣ a → d ∣ b → d ∣ result) := by
  constructor
  · rintro rfl
    exact ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b,
      Int.natCast_nonneg _, fun _ ha hb => Int.dvd_coe_gcd ha hb⟩
  · rintro ⟨ha, hb, hnonneg, hgreatest⟩
    exact Int.dvd_antisymm hnonneg (Int.natCast_nonneg _) (Int.dvd_coe_gcd ha hb)
      (hgreatest _ (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b))

def problem_spec
    (implementation : Int → Int → Int)
    (a b : Int) : Prop :=
  ∀ h_pre : precondition a b,
    postcondition a b h_pre
      (fun a b _ => implementation a b)
      (implementation a b)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (a b: Int) : Int :=
(Int.gcd a b)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b: Int)
: Spec.problem_spec Impl.implementation a b
:=
by
  intro h_pre
  rfl

end Proof

end P013
