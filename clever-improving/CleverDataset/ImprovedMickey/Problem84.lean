import CleverImports

/-
Function: def solve(n: int) -> str

Given a positive integer N, sum its decimal digits and return the sum as a binary string without a prefix.
-/

namespace P084

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  0 < n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      String)
    (result : String) : Prop :=
  result.all (fun c => c = '0' ∨ c = '1') ∧
    Nat.ofDigits 2 (result.data.map (fun c => if c = '0' then 0 else 1)).reverse =
      (Nat.digits 10 n).sum

def problem_spec
    (implementation : Nat → String)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n: Nat) : String :=
  ((Nat.digits 2 (Nat.digits 10 n).sum).reverse.map (fun d => if d = 0 then '0' else '1')).asString

-- Helper lemma: mapping binary digits to chars and back is identity
private lemma map_binary_roundtrip (l : List Nat) (h : ∀ d ∈ l, d < 2) :
    (l.map (fun d => if d = 0 then '0' else '1')).map (fun c => if c = '0' then 0 else 1) = l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons]
    have hd : d < 2 := h d (List.mem_cons.mpr (Or.inl rfl))
    have hds : ∀ x ∈ ds, x < 2 := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [ih hds]
    congr 1
    interval_cases d <;> simp

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  have hn := h_pre
  constructor
  · -- All chars in the result are '0' or '1'
    rw [String.all_iff]
    intro c hc
    change c ∈ (List.map (fun d => if d = 0 then '0' else '1') (Nat.digits 2 (Nat.digits 10 n).sum).reverse) at hc
    simp only [List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    split_ifs with h <;> simp
  · -- The binary string decodes back to the digit sum
    set s := (Nat.digits 10 n).sum
    change Nat.ofDigits 2
      ((List.map (fun d => if d = 0 then '0' else '1') (Nat.digits 2 s).reverse).map
        (fun c => if c = '0' then 0 else 1)).reverse = s
    rw [map_binary_roundtrip]
    · rw [List.reverse_reverse]
      exact Nat.ofDigits_digits 2 s
    · intro d hd
      simp only [List.mem_reverse] at hd
      exact Nat.digits_lt_base (by norm_num) hd

end Proof

end P084
