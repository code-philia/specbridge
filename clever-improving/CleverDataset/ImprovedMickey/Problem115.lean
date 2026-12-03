import CleverImports

/-
Function: def max_fill_count(grid : list[list[int]], capacity : int) -> int

You are given a rectangular grid of wells. Each row represents a single well,
and each 1 in a row represents a single unit of water.
Each well has a corresponding bucket that can be used to extract water from it,
and all buckets have the same capacity.
Your task is to use the buckets to empty the wells.
Each lowering removes up to the capacity from one well. Return the total
number of lowerings needed across all wells.
Constraints:
    * all wells have the same length
    * 1 <= grid.length <= 10^2
    * 1 <= row length <= 10^2
    * grid[i][j] -> 0 | 1
    * 1 <= capacity <= 10
-/

namespace P115

namespace Spec

-- Ground-truth specification

def precondition
    (grid : List (List Nat))
    (capacity : Nat) : Prop :=
  1 ≤ grid.length ∧
    grid.length ≤ 100 ∧
    1 ≤ capacity ∧
    capacity ≤ 10 ∧
    (∃ width : Nat,
      1 ≤ width ∧
      width ≤ 100 ∧
      ∀ row ∈ grid,
        row.length = width) ∧
    ∀ row ∈ grid,
      ∀ cell ∈ row,
        cell = 0 ∨ cell = 1

def postcondition
    (grid : List (List Nat))
    (capacity : Nat)
    (h_pre : precondition grid capacity)
    (implementation :
      (grid : List (List Nat)) →
      (capacity : Nat) →
      (h_pre : precondition grid capacity) →
      Nat)
    (result : Nat) : Prop :=
  result = (grid.map (fun row =>
      row.sum / capacity +
        (if row.sum % capacity > 0 then 1 else 0))).sum

def problem_spec
    (implementation : List (List Nat) → Nat → Nat)
    (grid : List (List Nat))
    (capacity : Nat) : Prop :=
  ∀ h_pre : precondition grid capacity,
    postcondition grid capacity h_pre
      (fun grid capacity _ => implementation grid capacity)
      (implementation grid capacity)

end Spec

namespace Impl

def implementation (grid : List (List Nat)) (capacity : Nat) : Nat :=
  (grid.map (fun row =>
    row.sum / capacity + if row.sum % capacity > 0 then 1 else 0)).sum

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(grid: List (List Nat))
(capacity: Nat)
: Spec.problem_spec Impl.implementation grid capacity
:= by
  intro _
  rfl

end Proof

end P115
