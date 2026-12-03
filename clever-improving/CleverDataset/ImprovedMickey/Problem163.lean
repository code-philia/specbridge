import CleverImports

/-
Function: def generate_integers(a : Nat, b : Nat) -> List Nat

Given two positive integers a and b, return the even integers from the
smaller endpoint to the larger endpoint, inclusive, in increasing order.
The Improved version includes even integers greater than 8.
-/

namespace P163

namespace Spec

-- Ground-truth specification

def precondition
    (a : Nat)
    (b : Nat) : Prop :=
  0 < a ∧ 0 < b

def postcondition
    (a : Nat)
    (b : Nat)
    (h_pre : precondition a b)
    (implementation :
      (a : Nat) →
      (b : Nat) →
      (h_pre : precondition a b) →
      List Nat)
    (result : List Nat) : Prop :=
  let isAscendingBy2 (r : List Nat) :=
    ∀ i, i < r.length - 1 → r[i + 1]! - r[i]! = 2
  result.all (fun n => n % 2 = 0) ∧
    isAscendingBy2 result ∧
    let min_a_b := min a b
    let max_a_b := max a b
    if min_a_b = max_a_b ∧ min_a_b % 2 = 1 then
      result = []
    else
      result[0]! = (if 2 ∣ min_a_b then min_a_b else min_a_b + 1) ∧
      result[result.length - 1]! =
        (if 2 ∣ max_a_b then max_a_b else max_a_b - 1)

def problem_spec
    (implementation : Nat → Nat → List Nat)
    (a : Nat)
    (b : Nat) : Prop :=
  ∀ h_pre : precondition a b,
    postcondition a b h_pre
      (fun a b _ => implementation a b)
      (implementation a b)

end Spec

namespace Impl

def firstEven (a b : Nat) : Nat :=
  min a b + min a b % 2

def countEven (a b : Nat) : Nat :=
  (max a b + 2 - firstEven a b) / 2


-- Ground-truth implementation
def implementation (a b : Nat) : List Nat :=
  (List.range (countEven a b)).map (fun i => firstEven a b + 2 * i)

lemma length_impl (a b : Nat) : (implementation a b).length = countEven a b := by
  simp [implementation]

lemma get_impl (a b i : Nat) (hi : i < countEven a b) :
    (implementation a b)[i]! = firstEven a b + 2 * i := by
  have hlen : i < (implementation a b).length := by rw [length_impl]; exact hi
  rw [getElem!_pos _ i hlen]
  simp [implementation]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b: Nat)
: Spec.problem_spec Impl.implementation a b := by
  intro h_pre
  rcases h_pre with ⟨ha,hb⟩
  have hlu : min a b ≤ max a b := le_trans (min_le_left _ _) (le_max_left _ _)
  have hl : 0 < min a b := lt_min ha hb
  have hf : firstEven a b % 2 = 0 := by unfold firstEven; omega
  unfold Spec.postcondition
  refine ⟨?_, ?_, ?_⟩
  · simp only [implementation, List.all_eq_true, List.mem_map]
    rintro x ⟨i, hi, rfl⟩
    simp only [decide_eq_true_eq]
    omega
  · intro i hi
    rw [length_impl] at hi
    rw [get_impl a b (i + 1) (by omega), get_impl a b i (by omega)]
    omega
  · dsimp only
    by_cases he : min a b = max a b ∧ min a b % 2 = 1
    · rw [if_pos he]
      have hc : countEven a b = 0 := by unfold countEven firstEven; omega
      simp [implementation, hc]
    · rw [if_neg he]
      have hc : 0 < countEven a b := by unfold countEven firstEven; omega
      rw [get_impl a b 0 hc, length_impl, get_impl a b (countEven a b - 1) (by omega)]
      simp only [Nat.dvd_iff_mod_eq_zero]
      unfold countEven firstEven at *
      split_ifs <;> omega

end Proof

end P163
