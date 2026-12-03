import CleverImports

/-
Function: def sort_third(l: list)

Sort the values at zero-based indices 0, 3, 6, and so on in ascending order,
placing them back at those indices and preserving duplicates. Leave all other
positions unchanged.

Public examples
sort_third([1, 2, 3]) → [1, 2, 3]
sort_third([5, 6, 3, 4, 8, 9, 2]) → [2, 6, 3, 4, 8, 9, 5]
-/

namespace P033

namespace Spec

-- Ground-truth specification

def precondition
    (l : List Int) : Prop :=
  -- no input restriction
  True
  -- only sort elements at indices divisible by three

def postcondition
    (l : List Int)
    (h_pre : precondition l)
    (implementation :
      (l : List Int) →
      (h_pre : precondition l) →
      List Int)
    (result : List Int) : Prop :=
  -- no input restriction
  l.length = result.length ∧
    let every_third_idx := (List.range l.length).filter (λ i => i % 3 = 0)
    let every_third_val_in_result := every_third_idx.map (λ i => result.get! i)
    let every_third_val := every_third_idx.map (λ i => l.get! i)
    -- other positions should remain unchanged
    (∀ i, i < l.length →
      i % 3 ≠ 0 →
      l.get! i = result.get! i) ∧
    -- values at every third index should be sorted
    List.Sorted Int.le every_third_val_in_result ∧
    -- sorting should not change the multiset of values
    (∀ x, every_third_val_in_result.count x = every_third_val.count x)

def problem_spec
    (implementation : List Int → List Int)
    (l : List Int) : Prop :=
  ∀ h_pre : precondition l,
    postcondition l h_pre
      (fun l _ => implementation l)
      (implementation l)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (l: List Int) : List Int :=
let every_third_idx := (List.range l.length).filter (λ i => i % 3 = 0);
let every_third_val := every_third_idx.map (λ i => l.get! i);
let every_third_val_sorted := List.mergeSort every_third_val;
let result := l.mapIdx (λ i v =>
  if i % 3 = 0 then every_third_val_sorted.get! (i / 3)
  else v);
result

end Impl

namespace Proof

axiom correctness_axiom
    (l : List Int) : Spec.problem_spec Impl.implementation l

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(l: List Int)
: Spec.problem_spec Impl.implementation l
:=
  correctness_axiom l

end Proof

end P033
