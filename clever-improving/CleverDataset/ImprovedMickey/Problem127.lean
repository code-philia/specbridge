import CleverImports

/-
Function: def intersection(interval1: Tuple[Int, Int], interval2: Tuple[Int, Int]) -> str

You are given two intervals,
where each interval is a pair of integers. For example, interval = (start, end) = (1, 2).
The given intervals are closed which means that the interval (start, end)
includes both start and end.
For each given interval, it is assumed that its start is less or equal its end.
Your task is to determine whether the length of intersection of these two
intervals is a prime number.
Example, the intersection of the intervals (1, 3), (2, 4) is (2, 3)
which its length is 1, which not a prime number.
If the length of the intersection is a prime number, return "YES",
otherwise, return "NO".
If the two intervals don't intersect, return "NO".
-/

namespace P127

namespace Spec

-- Ground-truth specification

def precondition
    (interval1 : Int × Int)
    (interval2 : Int × Int) : Prop :=
  interval1.1 ≤ interval1.2 ∧ interval2.1 ≤ interval2.2

def postcondition
    (interval1 : Int × Int)
    (interval2 : Int × Int)
    (h_pre : precondition interval1 interval2)
    (implementation :
      (interval1 : Int × Int) →
      (interval2 : Int × Int) →
      (h_pre : precondition interval1 interval2) →
      String)
    (result : String) : Prop :=
  let s1 := interval1.1
    let e1 := interval1.2
    let s2 := interval2.1
    let e2 := interval2.2
    let intersectionStart := max s1 s2
    let intersectionEnd := min e1 e2
    let hasIntersection := intersectionStart ≤ intersectionEnd
    let isPrime := Nat.Prime (intersectionEnd - intersectionStart).toNat
    (result = "YES" ↔ hasIntersection ∧ isPrime) ∧
    (result = "NO" ↔ ¬hasIntersection ∨ ¬isPrime) ∧
    (result = "YES" ∨ result = "NO")

def problem_spec
    (implementation : Int × Int → Int × Int → String)
    (interval1 : Int × Int)
    (interval2 : Int × Int) : Prop :=
  ∀ h_pre : precondition interval1 interval2,
    postcondition interval1 interval2 h_pre
      (fun interval1 interval2 _ => implementation interval1 interval2)
      (implementation interval1 interval2)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (interval1: Int × Int) (interval2: Int × Int) : String :=
let (s1, e1) := interval1
let (s2, e2) := interval2
let intersectionStart := max s1 s2
let intersectionEnd := min e1 e2
let hasIntersection := intersectionStart ≤ intersectionEnd
let isPrime := Nat.Prime (intersectionEnd - intersectionStart).toNat
if hasIntersection ∧ isPrime then "YES" else "NO"

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(interval1: Int × Int)
(interval2: Int × Int)
: Spec.problem_spec Impl.implementation interval1 interval2 := by
  intro _
  rcases interval1 with ⟨s1,e1⟩
  rcases interval2 with ⟨s2,e2⟩
  simp only [Spec.postcondition, implementation]
  split_ifs with h
  · simp only [String.reduceEq, true_iff, false_iff, true_or, and_true]
    exact ⟨h, by tauto⟩
  · simp only [String.reduceEq, true_iff, false_iff, or_true, and_true]
    exact ⟨h, by tauto⟩

end Proof

end P127
