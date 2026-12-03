import CleverImports

/-
Function: def remove_duplicates(numbers: List[int]) -> List[int]

From a list of integers, remove all elements that occur more than once.
Keep order of elements left the same as in the input.

Public examples
remove_duplicates([1, 2, 3, 2, 4]) → [1, 3, 4]
-/

namespace P026

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      List Int)
    (result : List Int) : Prop :=
  result = numbers.filter (fun x => numbers.count x = 1)

def problem_spec
    (implementation : List Int → List Int)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Int) : List Int :=
Id.run do
  let mut result := []
  for number in numbers do
    if numbers.count number = 1 then
      result := result ++ [number]
  return result

end Impl

namespace Proof

private def loopBody' (outer : List Int) (number : Int) (r : List Int) :
    Id (ForInStep (List Int)) :=
  if List.count number outer = 1 then
    do pure PUnit.unit; pure (ForInStep.yield (r ++ [number]))
  else
    do pure PUnit.unit; pure (ForInStep.yield r)

private lemma loopBody'_eq (outer : List Int) (number : Int) (r : List Int) :
    loopBody' outer number r =
      ForInStep.yield (if List.count number outer = 1 then r ++ [number] else r) := by
  simp [loopBody']; split_ifs <;> rfl

private lemma forIn_filter_general (outer : List Int) (l : List Int) (acc : List Int) :
    (forIn l acc (loopBody' outer) : Id (List Int)) =
    acc ++ l.filter (fun n => List.count n outer = 1) := by
  induction l generalizing acc with
  | nil =>
      rw [List.forIn_nil]
      simp [Id.pure_eq]
  | cons h t ih =>
      rw [List.forIn_cons, loopBody'_eq]
      split_ifs with hc
      · change forIn t (acc ++ [h]) (loopBody' outer) = _
        rw [ih (acc ++ [h])]
        simp [List.filter, hc, List.append_assoc]
      · change forIn t acc (loopBody' outer) = _
        rw [ih acc]
        simp [List.filter, hc]

private lemma impl_eq_filter (numbers : List Int) :
    Impl.implementation numbers = numbers.filter (fun n => numbers.count n = 1) := by
  unfold Impl.implementation
  simp only [Id.run]
  have h1 : (fun number r =>
      if List.count number numbers = 1 then
        (do (pure PUnit.unit : Id PUnit); pure (ForInStep.yield (r ++ [number])))
      else
        (do (pure PUnit.unit : Id PUnit); pure (ForInStep.yield r))) = loopBody' numbers := by
    ext number r
    simp [loopBody']
  conv_lhs =>
    arg 1
    rw [show (fun number r =>
        if List.count number numbers = 1 then
          (do (pure PUnit.unit : Id PUnit); pure (ForInStep.yield (r ++ [number])))
        else
          (do (pure PUnit.unit : Id PUnit); pure (ForInStep.yield r))) = loopBody' numbers from h1]
  simp only [Id.pure_eq, Id.bind_eq]
  rw [forIn_filter_general]
  simp

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Int)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  exact impl_eq_filter numbers

end Proof

end P026
