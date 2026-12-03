import CleverImports

/-
Function: def decimal_to_binary(decimal: nat) -> string

Convert the nonnegative decimal input to a binary string. Use only 0 and 1
for the digits, with the most significant digit first, then prefix and suffix
the digits with the literal string "db".

Public examples
decimal_to_binary(15) → "db1111db"
decimal_to_binary(32) → "db100000db"
-/

namespace P079

namespace Spec

-- Ground-truth specification

def precondition
    (decimal : Nat) : Prop :=
  True

def postcondition
    (decimal : Nat)
    (h_pre : precondition decimal)
    (implementation :
      (decimal : Nat) →
      (h_pre : precondition decimal) →
      String)
    (result : String) : Prop :=
  4 < result.length ∧
    result.drop (result.length - 2) = "db" ∧
    result.take 2 = "db" ∧
    let resultTrimmed :=
      (result.toList.drop 2).dropLast.dropLast.map (fun c => c.toNat - '0'.toNat)
    decimal = Nat.ofDigits 2 resultTrimmed.reverse

def problem_spec
    (implementation : Nat → String)
    (decimal : Nat) : Prop :=
  ∀ h_pre : precondition decimal,
    postcondition decimal h_pre
      (fun decimal _ => implementation decimal)
      (implementation decimal)

end Spec

namespace Impl

def binaryDigits (n : Nat) : List Nat :=
  if n = 0 then [0] else (Nat.digits 2 n).reverse

def binaryChars (n : Nat) : List Char :=
  (binaryDigits n).map (fun d => if d = 0 then '0' else '1')

def implementation (decimal : Nat) : String :=
  String.mk (['d', 'b'] ++ binaryChars decimal ++ ['d', 'b'])

private lemma binaryDigits_nonempty (n : Nat) : binaryDigits n ≠ [] := by
  unfold binaryDigits
  split_ifs with h
  · simp
  · simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr h : Nat.digits 2 n ≠ [])

private lemma binaryDigits_lt (n d : Nat) (hd : d ∈ binaryDigits n) : d < 2 := by
  unfold binaryDigits at hd
  split_ifs at hd with h
  · simp only [List.mem_singleton] at hd
    omega
  · exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma binaryChars_decode (n : Nat) :
    (binaryChars n).map (fun c => c.toNat - '0'.toNat) = binaryDigits n := by
  unfold binaryChars
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (binaryDigits n)]
  apply List.map_congr_left
  intro d hd
  have := binaryDigits_lt n d hd
  interval_cases d <;> rfl

private lemma binaryDigits_decode (n : Nat) : Nat.ofDigits 2 (binaryDigits n).reverse = n := by
  unfold binaryDigits
  split_ifs with h
  · subst n
    rfl
  · simpa using Nat.ofDigits_digits 2 n

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(decimal: Nat)
: Spec.problem_spec Impl.implementation decimal
:= by
  intro _
  unfold Spec.postcondition
  have hpos : 0 < (binaryChars decimal).length := by
    simp only [binaryChars, List.length_map, List.length_pos_iff]
    exact binaryDigits_nonempty decimal
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [implementation] using hpos
  · rw [String.drop_eq]
    change String.mk ((['d', 'b'] ++ binaryChars decimal ++ ['d', 'b']).drop
      ((['d', 'b'] ++ binaryChars decimal ++ ['d', 'b']).length - 2)) = "db"
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append,
      List.length_nil]
    have hlen : (binaryChars decimal).length + (0 + 1 + 1) + 1 + 1 - 2 =
        (binaryChars decimal).length + 2 := by omega
    rw [hlen]
    simp
  · rw [String.take_eq]
    rfl
  · change decimal = Nat.ofDigits 2
      (((['d', 'b'] ++ binaryChars decimal ++ ['d', 'b']).drop 2).dropLast.dropLast.map
        (fun c => c.toNat - '0'.toNat)).reverse
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.dropLast_append_of_ne_nil (by decide : ['d', 'b'] ≠ []),
      List.dropLast_append_of_ne_nil (by decide : ['d'] ≠ []),
      List.dropLast_cons₂, List.dropLast_singleton, List.append_nil]
    rw [binaryChars_decode, binaryDigits_decode]

end Proof

end P079
