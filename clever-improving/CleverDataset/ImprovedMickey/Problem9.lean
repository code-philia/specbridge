import CleverImports

/-
Function: def rolling_max(numbers: List[int]) -> List[int]

Return one maximum per input position. At each position, take the maximum of
all elements from the start of the list through that position, inclusive.
An empty list gives an empty list.

Public examples
rolling_max([1, 2, 3, 2, 3, 4, 2]) → [1, 2, 3, 3, 3, 4, 4]
-/

namespace P009

namespace Spec

def precondition (numbers : List Int) : Prop := True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      List Int)
    (result : List Int) : Prop :=
  result.length = numbers.length ∧
  ∀ i : Nat, i < numbers.length →
    result[i]! ∈ numbers.take (i + 1) ∧
    ∀ j : Nat, j ≤ i → numbers[j]! ≤ result[i]!

def problem_spec
    (implementation : List Int → List Int)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementation (numbers : List Int) : List Int :=
  match numbers with
  | [] => []
  | x :: xs =>
      let rec rolling_max (nums : List Int) (results : List Int)
          (acc : Int) : List Int :=
        match nums with
        | [] => results
        | n :: ns =>
            let new_acc := max acc n
            rolling_max ns (results ++ [new_acc]) new_acc
      rolling_max xs [x] x

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: List Int → List Int)
-- inputs
(numbers: List Int) :=
-- spec
let spec (result: List Int) :=
result.length = numbers.length ∧
∀ i, i < numbers.length →
(result[i]! ∈ numbers.take (i + 1) ∧
∀ j, j ≤ i → numbers[j]! ≤ result[i]!);
-- program termination
∃ result, implementation numbers = result ∧
spec result


-- Helper: standalone version of rolling_max for easier reasoning
private def rmax (nums : List Int) (results : List Int) (acc : Int) : List Int :=
  match nums with
  | [] => results
  | n :: ns => rmax ns (results ++ [max acc n]) (max acc n)

private lemma rmax_eq_impl (nums results acc) :
    Impl.implementation.rolling_max nums results acc = rmax nums results acc := by
  induction nums generalizing results acc with
  | nil => simp [Impl.implementation.rolling_max, rmax]
  | cons n ns ih => simp [Impl.implementation.rolling_max, rmax, ih]

-- rmax distributes over append: rmax nums results acc = results ++ rmax nums [] acc
private lemma rmax_append (nums results acc) :
    rmax nums results acc = results ++ rmax nums [] acc := by
  induction nums generalizing results acc with
  | nil => simp [rmax]
  | cons n ns ih =>
    simp [rmax]
    rw [ih (results ++ [max acc n]) (max acc n)]
    rw [ih [max acc n] (max acc n)]
    simp [List.append_assoc]

private lemma rmax_length (nums results acc) :
    (rmax nums results acc).length = results.length + nums.length := by
  induction nums generalizing results acc with
  | nil => simp [rmax]
  | cons n ns ih =>
    simp [rmax, ih, List.length_append]
    ring

-- For i < results.length, the i-th element of rmax is results[i]!
private lemma rmax_get_prefix (nums results acc i) (hi : i < results.length) :
    (rmax nums results acc)[i]! = results[i]! := by
  rw [rmax_append]
  simp [List.getElem?_append_left hi]

-- For k < nums.length, the (results.length + k)-th element of rmax is (rmax nums [] acc)[k]!
private lemma rmax_get_suffix (nums results acc k) (hk : k < nums.length) :
    (rmax nums results acc)[results.length + k]! = (rmax nums [] acc)[k]! := by
  rw [rmax_append]
  have h : results.length ≤ results.length + k := Nat.le_add_right _ _
  simp [List.getElem?_append_right h]

-- The k-th element of rmax nums [] acc equals foldl max acc (nums.take (k+1))
private lemma rmax_val (nums acc k) (hk : k < nums.length) :
    (rmax nums [] acc)[k]! = (nums.take (k + 1)).foldl max acc := by
  induction nums generalizing acc k with
  | nil => simp at hk
  | cons n ns ih =>
    rw [show rmax (n :: ns) [] acc = rmax ns [max acc n] (max acc n) from by simp [rmax]]
    cases k with
    | zero =>
      rw [rmax_get_prefix ns [max acc n] (max acc n) 0 (by simp)]
      simp
    | succ k' =>
      simp at hk
      conv_lhs =>
        rw [show k' + 1 = [max acc n].length + k' from by simp; ring]
      rw [rmax_get_suffix ns [max acc n] (max acc n) k' hk]
      rw [ih (max acc n) k' hk]
      simp [List.take_succ_cons, List.foldl_cons]

-- foldl max result is ≥ acc
private lemma foldl_max_ge_acc' (l : List Int) (acc : Int) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons h t ih =>
    simp [List.foldl]
    exact le_trans (le_max_left acc h) (ih _)

-- foldl max result is ≥ each element of l
private lemma foldl_max_ge_elem (l : List Int) (acc : Int) (j : Nat) (hj : j < l.length) :
    l[j]! ≤ l.foldl max acc := by
  rw [getElem!_pos l j hj]
  induction l generalizing acc j with
  | nil => simp at hj
  | cons h t ih =>
    simp [List.foldl]
    cases j with
    | zero =>
      simp
      exact le_trans (le_max_right acc h) (foldl_max_ge_acc' t _)
    | succ j' =>
      simp at hj
      simp
      exact ih (max acc h) j' hj

-- foldl max result is either acc or in l
private lemma foldl_max_mem_or_eq (l : List Int) (acc : Int) :
    l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons h t ih =>
    simp [List.foldl]
    cases ih (max acc h) with
    | inl heq =>
      rw [heq]
      rcases le_or_gt acc h with hle | hlt
      · right; left; simp [max_eq_right hle]
      · left; simp [max_eq_left (le_of_lt hlt)]
    | inr hmem =>
      right; right; exact hmem

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(numbers: List Int)
: reference_spec Impl.implementation numbers
:= by
  simp only [reference_spec]
  refine ⟨Impl.implementation numbers, rfl, ?_⟩
  simp only [Impl.implementation]
  split
  · -- empty list
    simp
  · rename_i x xs
    rw [rmax_eq_impl]
    constructor
    · -- length
      rw [rmax_length]; simp; ring
    · -- spec for each index i
      intro i hi
      simp only [List.length_cons] at hi
      constructor
      · -- result[i]! ∈ (x :: xs).take (i+1)
        cases i with
        | zero =>
          rw [rmax_get_prefix xs [x] x 0 (by simp)]
          simp
        | succ i' =>
          have hi' : i' < xs.length := by omega
          have hstep : (rmax xs [x] x)[i' + 1]! = (rmax xs [] x)[i']! := by
            have : i' + 1 = 1 + i' := by omega
            rw [this]; exact rmax_get_suffix xs [x] x i' hi'
          rw [hstep, rmax_val xs x i' hi']
          rcases foldl_max_mem_or_eq (xs.take (i' + 1)) x with heq2 | hmem
          · rw [heq2]; simp [List.mem_cons]
          · simp only [List.take_succ_cons, List.mem_cons]
            right; exact hmem
      · -- ∀ j ≤ i, (x :: xs)[j]! ≤ result[i]!
        intro j hj
        cases i with
        | zero =>
          simp at hj; subst hj
          rw [rmax_get_prefix xs [x] x 0 (by simp)]
          simp
        | succ i' =>
          have hi' : i' < xs.length := by omega
          have hstep : (rmax xs [x] x)[i' + 1]! = (rmax xs [] x)[i']! := by
            have : i' + 1 = 1 + i' := by omega
            rw [this]; exact rmax_get_suffix xs [x] x i' hi'
          rw [hstep, rmax_val xs x i' hi']
          cases j with
          | zero =>
            simp
            exact foldl_max_ge_acc' _ _
          | succ j' =>
            simp only [List.getElem!_cons_succ]
            have hj' : j' < xs.length := by omega
            have hj'_le : j' < i' + 1 := by omega
            have htake_len : j' < (xs.take (i' + 1)).length := by
              rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj'_le, hj'⟩
            have heq : xs[j']! = (xs.take (i' + 1))[j']! := by
              rw [getElem!_pos xs j' hj', getElem!_pos _ j' htake_len]
              exact (List.getElem_take (j := i' + 1)).symm
            rw [heq]
            exact foldl_max_ge_elem (xs.take (i' + 1)) x j' htake_len




theorem correctness (numbers : List Int) :
    Spec.problem_spec Impl.implementation numbers := by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness numbers
  change Impl.implementation numbers = result at heq
  simpa only [← heq, Spec.postcondition] using hspec

end Proof

end P009
