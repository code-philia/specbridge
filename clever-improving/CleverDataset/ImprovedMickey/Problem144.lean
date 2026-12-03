import CleverImports

/-
Function: def simplify(x: str, n: str) -> Bool

Your task is to implement a function that will simplify the expression
x * n. The function returns True if x * n evaluates to a whole number and False
otherwise. Both x and n, are string representation of a fraction, and have the following format,
<numerator>/<denominator> where the numerator is a non-negative whole number and the denominator
is a positive whole number. Each field is a non-empty string of decimal
digits. The Improved version tests the exact product of the fractions.
-/

namespace P144

namespace Spec

-- Ground-truth specification

def precondition
    (x : String)
    (n : String) : Prop :=
  let fx := x.splitOn "/"
    let fn := n.splitOn "/"
    fx.length = 2 ∧
      fn.length = 2 ∧
      fx.all String.isNat ∧
      fn.all String.isNat ∧
      fx[1]!.toNat! ≠ 0 ∧
      fn[1]!.toNat! ≠ 0

def postcondition
    (x : String)
    (n : String)
    (h_pre : precondition x n)
    (implementation :
      (x : String) →
      (n : String) →
      (h_pre : precondition x n) →
      Bool)
    (result : Bool) : Prop :=
  let fx := x.splitOn "/"
    let fn := n.splitOn "/"
    let p1 := fx[0]!.toNat!
    let q1 := fx[1]!.toNat!
    let p2 := fn[0]!.toNat!
    let q2 := fn[1]!.toNat!
    result ↔ (∃ k : Nat, k * q1 * q2 = p1 * p2)

def problem_spec
    (implementation : String → String → Bool)
    (x : String)
    (n : String) : Prop :=
  ∀ h_pre : precondition x n,
    postcondition x n h_pre
      (fun x n _ => implementation x n)
      (implementation x n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (x n : String) : Bool :=
  let fx := x.splitOn "/"
  let fn := n.splitOn "/"
  decide ((fx[1]!.toNat! * fn[1]!.toNat!) ∣ (fx[0]!.toNat! * fn[0]!.toNat!))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x: String) (n: String)
: Spec.problem_spec Impl.implementation x n := by
  intro _
  simp only [Spec.postcondition, implementation, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hk.symm⟩

end Proof

end P144
