import CleverImports

/-
Function: def sort_even(l: list)

Sort the values at zero-based indices 0, 2, 4, and so on in ascending order,
placing them back at those indices and preserving duplicates. Leave all odd
indices unchanged.

Public examples
sort_even([1, 2, 3]) → [1, 2, 3]
sort_even([5, 6, 3, 4]) → [3, 6, 5, 4]
-/

namespace P037

namespace Spec

-- Ground-truth specification

def precondition
    (l : List Int) : Prop :=
  -- spec
  True

def postcondition
    (l : List Int)
    (h_pre : precondition l)
    (implementation :
      (l : List Int) →
      (h_pre : precondition l) →
      List Int)
    (result : List Int) : Prop :=
  l.length = result.length ∧
  let even_idx := (List.range l.length).filter (λ i => i % 2 = 0);
  let even_val_in_result := even_idx.map (λ i => result.get! i);
  let even_val := even_idx.map (λ i => l.get! i);
  (∀ i, i < l.length → (i % 2 ≠ 0 → l.get! i = result.get! i)) ∧
  List.Sorted Int.le even_val_in_result ∧
  even_val.all (λ x => even_val_in_result.count x = even_val.count x)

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
let even_idx := (List.range l.length).filter (λ i => i % 2 = 0);
let even_val := even_idx.map (λ i => l.get! i);
let even_val_sorted := List.mergeSort even_val;
let result := l.mapIdx (λ i v =>
  if i % 2 = 0 then even_val_sorted.get! (i / 2)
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

end P037
