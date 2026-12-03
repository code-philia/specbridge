import CleverImports

/-
Function: def rounded_avg(n: nat, m: nat) -> Option[string]

You are given two positive integers n and m, and your task is to compute the
average of the integers from n through m (including n and m).
Round the average to the nearest integer, rounding a half-integer up.
Return `some` of the binary string with a `0b` prefix.
If n is greater than m, return `none`.
-/

namespace P103

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat)
    (m : Nat) : Prop :=
  0 < n ∧ 0 < m

def postcondition
    (n : Nat)
    (m : Nat)
    (h_pre : precondition n m)
    (implementation :
      (n : Nat) →
      (m : Nat) →
      (h_pre : precondition n m) →
      Option String)
    (result : Option String) : Prop :=
  (n > m ↔ result.isNone) ∧
    (n ≤ m ↔ result.isSome) ∧
    (n ≤ m →
      result.isSome ∧
      let val := Option.getD result ""
      let xs := List.Ico n (m + 1)
      let avg := (2 * xs.sum + xs.length) / (2 * xs.length)
      val.take 2 = "0b" ∧
      Nat.ofDigits 2
        ((val.drop 2).toList.map (fun c => c.toNat - '0'.toNat)).reverse = avg)

def problem_spec
    (implementation : Nat → Nat → Option String)
    (n : Nat)
    (m : Nat) : Prop :=
  ∀ h_pre : precondition n m,
    postcondition n m h_pre
      (fun n m _ => implementation n m)
      (implementation n m)

end Spec

namespace Impl

-- Ground-truth implementation
def binary (n : Nat) : String :=
  "0b" ++ String.mk
    (if n = 0 then ['0'] else ((Nat.digits 2 n).map (fun d => if d = 0 then '0' else '1')).reverse)

def implementation (n m : Nat) : Option String :=
  if n > m then none else
    let xs := List.Ico n (m + 1)
    some (binary ((2 * xs.sum + xs.length) / (2 * xs.length)))

lemma binary_spec (n : Nat) :
    (binary n).take 2 = "0b" ∧
    Nat.ofDigits 2 (((binary n).drop 2).toList.map (fun c => c.toNat - '0'.toNat)).reverse = n := by
  have hd : ((Nat.digits 2 n).map
      (fun d => (if d = 0 then '0' else '1').toNat - '0'.toNat)) = Nat.digits 2 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hmem
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) hmem
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> decide
  by_cases hn : n = 0
  · subst n; decide
  · simp [binary, hn, String.take_eq, String.drop_eq, List.map_reverse,
      List.map_map, hd, Nat.ofDigits_digits]
    change Nat.ofDigits 2 ((Nat.digits 2 n).map
      (fun d => (if d = 0 then '0' else '1').toNat - '0'.toNat)) = n
    rw [hd, Nat.ofDigits_digits]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat) (m: Nat)
: Spec.problem_spec Impl.implementation n m
:= by
  intro _
  unfold Spec.postcondition implementation
  by_cases h : n > m
  · simp [h, show ¬ n ≤ m by omega]
  · have hle : n ≤ m := by omega
    simp only [h, hle, ↓reduceIte, Option.isNone_some, Option.isSome_some,
      Bool.false_eq_true, Bool.true_eq, iff_self, true_and, implies_true, Option.getD_some]
    intro _
    exact binary_spec _

end Proof

end P103
