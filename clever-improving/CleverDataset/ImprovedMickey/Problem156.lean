import CleverImports

/-
Function: def int_to_mini_roman(num: Nat) -> String

Given a positive integer, obtain its roman numeral equivalent as a string,
and return it in lowercase.
Restrictions: 1 <= num <= 1000
-/

namespace P156

def miniRomanDigit (one five ten : String) (digit : Nat) : String :=
  match digit with
  | 0 => ""
  | 1 => one
  | 2 => one ++ one
  | 3 => one ++ one ++ one
  | 4 => one ++ five
  | 5 => five
  | 6 => five ++ one
  | 7 => five ++ one ++ one
  | 8 => five ++ one ++ one ++ one
  | 9 => one ++ ten
  | _ => ""

def intToMiniRomanSpec (num : Nat) : String :=
  let thousands := if num / 1000 = 1 then "m" else ""
  let hundreds := miniRomanDigit "c" "d" "m" ((num / 100) % 10)
  let tens := miniRomanDigit "x" "l" "c" ((num / 10) % 10)
  let ones := miniRomanDigit "i" "v" "x" (num % 10)
  thousands ++ hundreds ++ tens ++ ones

namespace Spec

-- Ground-truth specification

def precondition
    (num : Nat) : Prop :=
  1 ≤ num ∧ num ≤ 1000

def postcondition
    (num : Nat)
    (h_pre : precondition num)
    (implementation :
      (num : Nat) →
      (h_pre : precondition num) →
      String)
    (result : String) : Prop :=
  result = intToMiniRomanSpec num

def problem_spec
    (implementation : Nat → String)
    (num : Nat) : Prop :=
  ∀ h_pre : precondition num,
    postcondition num h_pre
      (fun num _ => implementation num)
      (implementation num)

end Spec

namespace Impl

def implementation (num : Nat) : String := intToMiniRomanSpec num

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(num: Nat)
: Spec.problem_spec Impl.implementation num := by
  intro _
  rfl

end Proof

end P156
