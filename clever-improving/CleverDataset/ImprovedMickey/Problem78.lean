import CleverImports

/-
Function: def hex_key(num: string) -> int

You have been tasked to write a function that receives
a hexadecimal number as a string and counts the number of hexadecimal
digits that are primes (prime number, or a prime, is a natural number
greater than 1 that is not a product of two smaller natural numbers).
Hexadecimal digits are 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, A, B, C, D, E, F.
Prime numbers are 2, 3, 5, 7, 11, 13, 17,...
So you have to determine a number of the following digits: 2, 3, 5, 7,
B (=decimal 11), D (=decimal 13).
Note: you may assume the input is always correct or empty string,
and symbols A,B,C,D,E,F are always uppercase.

Public examples
hex_key("AB") → 1
hex_key("1077E") → 2
hex_key("ABED1A33") → 4
hex_key("123456789ABCDEF0") → 6
hex_key("2020") → 2
-/

namespace P078

namespace Spec

-- Ground-truth specification

def precondition
    (num : String) : Prop :=
  ∀ ch ∈ num.toList,
      ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
       'A', 'B', 'C', 'D', 'E', 'F'].contains ch = true

def postcondition
    (num : String)
    (h_pre : precondition num)
    (implementation :
      (num : String) →
      (h_pre : precondition num) →
      Int)
    (result : Int) : Prop :=
  result = Int.ofNat
      (num.toList.filter (fun ch => ['2', '3', '5', '7', 'B', 'D'].contains ch)).length

def problem_spec
    (implementation : String → Int)
    (num : String) : Prop :=
  ∀ h_pre : precondition num,
    postcondition num h_pre
      (fun num _ => implementation num)
      (implementation num)

end Spec

namespace Impl

def implementation (num: String) : Int :=
let IsPrimeHexDigit (c: Char): Int :=
    if c = '2' ∨ c = '3' ∨ c = '5' ∨ c = '7' ∨ c = 'B' ∨ c = 'D' then 1 else 0;
  num.foldl (λ acc a => acc + (IsPrimeHexDigit a)) 0


end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(num: String)
: Spec.problem_spec Impl.implementation num
:= by
  intro _
  unfold Spec.postcondition implementation
  rw [String.foldl_eq]
  change num.toList.foldl
      (fun acc c => acc + if c = '2' ∨ c = '3' ∨ c = '5' ∨ c = '7' ∨ c = 'B' ∨ c = 'D' then 1 else 0) 0 = _
  have aux : ∀ (cs : List Char) (acc : Int),
      cs.foldl (fun acc c => acc +
        if c = '2' ∨ c = '3' ∨ c = '5' ∨ c = '7' ∨ c = 'B' ∨ c = 'D' then 1 else 0) acc =
      acc + (cs.filter (fun c => ['2', '3', '5', '7', 'B', 'D'].contains c)).length := by
    intro cs
    induction cs with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases h : c = '2' ∨ c = '3' ∨ c = '5' ∨ c = '7' ∨ c = 'B' ∨ c = 'D'
      · simp [List.filter_cons, h, List.contains_iff_mem, List.mem_cons,
          Int.add_assoc, Int.add_comm]
      · simp [List.filter_cons, h, List.contains_iff_mem, List.mem_cons]
  simpa using aux num.toList 0

end Proof

end P078
