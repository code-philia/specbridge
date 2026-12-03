import CleverImports

/-
Function: def tri(n: int) -> List[int]

Everyone knows Fibonacci sequence, it was studied deeply by mathematicians in
the last couple centuries. However, what people don't know is Tribonacci sequence.
Tribonacci sequence is defined by the recurrence:
tri(0) = 1
tri(1) = 3
tri(n) = 1 + n / 2 for even n >= 2.
tri(n) = tri(n - 1) + tri(n - 2) + tri(n + 1) for odd n >= 3.
For example:
tri(2) = 1 + (2 / 2) = 2
tri(4) = 3
tri(3) = tri(2) + tri(1) + tri(4)
       = 2 + 3 + 3 = 8
You are given a non-negative integer number n, you have to a return a list of the
first n + 1 numbers of the Tribonacci sequence, from tri(0) to tri(n).
For example, tri(3) returns [1, 3, 2, 8].
-/

namespace P130

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  True

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      List Int)
    (result : List Int) : Prop :=
  result.length = n + 1 ∧
    ∀ i : Nat, i < result.length →
      (i = 0 → result[i]! = 1) ∧
      (i = 1 → result[i]! = 3) ∧
      (2 ≤ i ∧ i % 2 = 0 →
        result[i]! = 1 + (i / 2 : Nat)) ∧
      (2 ≤ i ∧ i % 2 = 1 →
        result[i]! =
          result[i - 1]! + result[i - 2]! + (1 + ((i + 1) / 2 : Nat)))

def problem_spec
    (implementation : Nat → List Int)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def tribonacciValue : Nat → Int
  | 0 => 1
  | 1 => 3
  | k + 2 =>
      if (k + 2) % 2 = 0 then
        (1 + ((k + 2) / 2 : Nat) : Int)
      else
        tribonacciValue (k + 1) + tribonacciValue k + (1 + ((k + 3) / 2 : Nat) : Int)


def implementation (n : Nat) : List Int :=
  (List.range (n + 1)).map tribonacciValue

lemma get_value (n i : Nat) (hi : i < n + 1) :
    (implementation n)[i]! = tribonacciValue i := by
  simp [implementation, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n := by
  intro _
  unfold Spec.postcondition
  refine ⟨by simp [implementation], ?_⟩
  intro i hi
  have hi' : i < n + 1 := by simpa [implementation] using hi
  rw [get_value n i hi']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro ⟨hge, he⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hj : j % 2 = 0 := by omega
    simp [tribonacciValue, Nat.add_comm 2 j, hj]
  · rintro ⟨hge, ho⟩
    rw [get_value n (i - 1) (by omega), get_value n (i - 2) (by omega)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hj : j % 2 = 1 := by omega
    simp [Nat.add_comm 2 j, tribonacciValue, hj, Nat.add_assoc]

end Proof

end P130
