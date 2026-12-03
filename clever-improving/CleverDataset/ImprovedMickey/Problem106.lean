import CleverImports

/-
Function: def f(n: int) -> List[int]

Implement the function f that takes n as a parameter,
and returns a list of size n, such that the value of the element at index i is the factorial of i if i is even
or the sum of numbers from 1 to i otherwise.
i starts from 1.
the factorial of i is the multiplication of the numbers from 1 to i (1 * 2 * ... * i).
-/

namespace P106

namespace Spec

-- Ground-truth specification

def precondition
    (n : Int) : Prop :=
  0 ≤ n

def postcondition
    (n : Int)
    (h_pre : precondition n)
    (implementation :
      (n : Int) →
      (h_pre : precondition n) →
      List Int)
    (result : List Int) : Prop :=
  (result.length : Int) = n ∧
    (∀ i : Nat, (1 ≤ i ∧ (i : Int) ≤ n ∧ Even i) →
      result[i - 1]! = (Nat.factorial i : Int)) ∧
    (∀ i : Nat, (1 ≤ i ∧ (i : Int) ≤ n ∧ Odd i) →
      result[i - 1]! = ((List.range (i + 1)).sum : Int))

def problem_spec
    (implementation : Int → List Int)
    (n : Int) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n: Int) : List Int :=
  (List.range n.toNat).map (fun k =>
    let i := k + 1
    if Even i then
      (Nat.factorial i : Int)
    else
      ((List.range (i + 1)).sum : Int))

-- Helper lemma: get the j-th element of implementation n
private lemma impl_getElem (n : Int) (j : Nat) (hj : j < n.toNat) :
    (implementation n)[j]! =
    if Even (j + 1) then (Nat.factorial (j + 1) : Int)
    else ((List.range (j + 2)).sum : Int) := by
  unfold implementation
  set l : List Int := (List.range n.toNat).map (fun k =>
    let i := k + 1
    if Even i then (Nat.factorial i : Int)
    else ((List.range (i + 1)).sum : Int)) with hl_def
  have hlen : j < l.length := by simp [l, hj]
  have h1 : l[j]! = l[j] := getElem!_pos l j hlen
  rw [h1]
  simp only [l, List.getElem_map]
  rw [List.getElem_range (by simp [hj])]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Int)
: Spec.problem_spec Impl.implementation n
:= by
  intro h_pre
  have hn : 0 ≤ n := h_pre
  unfold Spec.postcondition
  refine ⟨?_, ?_, ?_⟩
  · simp [implementation, Int.toNat_of_nonneg hn]
  · intro i ⟨hi1, hi2, he⟩
    rw [impl_getElem n (i - 1) (by omega)]
    simp [show i - 1 + 1 = i by omega, he]
  · intro i ⟨hi1, hi2, ho⟩
    rw [impl_getElem n (i - 1) (by omega)]
    simp [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
      Nat.not_even_iff_odd.mpr ho]

end Proof

end P106
