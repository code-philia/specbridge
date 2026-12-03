import CleverImports

/-
Function: def mean_absolute_deviation(numbers: List[float]) -> float

Given a nonempty list of numbers, compute its arithmetic mean. Return the
arithmetic mean of the absolute differences between each input number and that mean.

Public examples
mean_absolute_deviation([1.0, 2.0, 3.0, 4.0]) → 1.0
-/

namespace P004

namespace Spec

def precondition (numbers : List Rat) : Prop :=
  0 < numbers.length

def postcondition
    (numbers : List Rat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Rat) →
      (h_pre : precondition numbers) →
      Rat)
    (result : Rat) : Prop :=
  0 ≤ result ∧
  result * numbers.length * numbers.length =
    (numbers.map (fun x => |x * numbers.length - numbers.sum|)).sum

def problem_spec
    (implementation : List Rat → Rat)
    (numbers : List Rat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementation (numbers : List Rat) : Rat :=
  if numbers.length = 0 then 1.0
  else
    let mean := numbers.sum / numbers.length
    let abs_diffs := numbers.map (fun x => |x - mean|)
    abs_diffs.sum / abs_diffs.length

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: List Rat → Rat)
-- inputs
(numbers: List Rat) :=
-- spec
let spec (result: Rat):=
if numbers.length = 0 then
  result = 1.0
else
  0 ≤ result ∧
  result * numbers.length * numbers.length =
  (numbers.map (fun x => |x * numbers.length - numbers.sum|)).sum;
-- program terminates
∃ result, implementation numbers = result ∧
-- return value satisfies spec
spec result


-- Helper lemma: scaling absolute values
lemma abs_scale_sum (numbers : List Rat) (s : Rat) (n : Rat) (hn : n ≠ 0) (hn_pos : 0 < n) :
    n * (numbers.map (fun x => |(x * n - s) / n|)).sum =
    (numbers.map (fun x => |n * x - s|)).sum := by
  induction numbers with
  | nil => simp
  | cons a t ih =>
    simp [List.map_cons, List.sum_cons, mul_add]
    rw [← ih]
    congr 1
    rw [abs_div, abs_of_pos hn_pos]
    field_simp

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(numbers: List Rat)
: reference_spec Impl.implementation numbers := by
  unfold reference_spec Impl.implementation
  simp only []
  split_ifs with h
  · -- numbers.length = 0 case
    exact ⟨1.0, rfl, rfl⟩
  · -- numbers.length ≠ 0 case
    refine ⟨_, rfl, ?_, ?_⟩
    · -- 0 ≤ result
      apply div_nonneg
      · apply List.sum_nonneg
        intro x hx
        simp [List.mem_map] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact abs_nonneg _
      · exact Nat.cast_nonneg _
    · -- result * n * n = sum of |x * n - sum|
      have hn : (numbers.length : Rat) ≠ 0 := by exact_mod_cast h
      have hn_pos : (0 : Rat) < numbers.length := by
        exact_mod_cast Nat.pos_of_ne_zero h
      have hlen : (numbers.map (fun x => |x - numbers.sum / ↑numbers.length|)).length =
                  numbers.length := List.length_map _
      rw [hlen]
      field_simp
      -- Goal: ↑numbers.length * (map (|(x*n-s)/n|)).sum = (map (|n*x-s|)).sum
      exact abs_scale_sum numbers numbers.sum numbers.length hn hn_pos




theorem correctness (numbers : List Rat) :
    Spec.problem_spec Impl.implementation numbers := by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness numbers
  change Impl.implementation numbers = result at heq
  have hn : numbers.length ≠ 0 := Nat.ne_of_gt h_pre
  simpa [reference_spec, hn, ← heq, Spec.postcondition] using hspec

end Proof

end P004
