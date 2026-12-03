import CleverImports

/-
Function: def string_sequence(n: int) -> str

Given a nonnegative integer n, return the decimal representations of the integers
from 0 through n inclusive, joined by single spaces.

Public examples
string_sequence(0) → "0"
string_sequence(5) → "0 1 2 3 4 5"
-/

namespace P015

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- spec
  True   -- 输入任意自然数均可

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      String)
    (result : String) : Prop :=
  let result_nums := result.splitOn " "
  result_nums.length = n + 1 ∧
  ∀ (i : Nat) (hi : i < result_nums.length),
    result_nums.get ⟨i, hi⟩ = toString i

def problem_spec
    (implementation : Nat → String)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n: Nat) : String :=
(String.join (List.map (fun i => String.append i.repr " ") (List.range n))).append (n.repr)

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: Nat → String)
-- inputs
(n: Nat) :=
-- spec
let spec (result: String) :=
let result_nums := result.splitOn " ";
result_nums.length = n + 1 ∧
∀ i, i < n + 1 → result_nums[i]! = i.repr;
-- program termination
∃ result, implementation n = result ∧
spec result


-- Helper lemmas for the proof

-- Key: Impl.implementation (n+1) = Impl.implementation n ++ " " ++ (n+1).repr
private lemma impl_succ (n : Nat) : Impl.implementation (n + 1) = Impl.implementation n ++ " " ++ (n + 1).repr := by
  simp only [Impl.implementation, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  simp only [String.join]
  rw [List.foldl_append]
  simp only [List.foldl]
  rw [show ∀ (a b c : String), (a ++ b).append c = a ++ b ++ c from fun a b c => rfl]
  rw [show ∀ (a b : String), a.append b = a ++ b from fun a b => rfl]
  simp [String.append_assoc]
  conv_rhs => rw [show ∀ (a b : String), a.append b = a ++ b from fun a b => rfl]
  rw [String.append_assoc]

-- Helper lemmas for String.splitOnAux
private lemma atEnd_helper (pre tok rest : List Char) :
    (⟨pre ++ tok ++ rest⟩ : String).atEnd ⟨String.utf8Len pre + String.utf8Len tok⟩ = rest.isEmpty := by
  rw [show String.utf8Len pre + String.utf8Len tok = String.utf8Len (pre ++ tok) from by rw [String.utf8Len_append]]
  cases rest with
  | nil =>
    simp only [List.append_nil, List.isEmpty_nil]
    rw [show (⟨pre ++ tok⟩ : String) = ⟨pre ++ tok ++ []⟩ from by simp]
    exact (String.atEnd_of_valid (pre ++ tok) []).mpr rfl
  | cons c cs =>
    simp only [List.isEmpty_cons]
    have h := (String.atEnd_of_valid (pre ++ tok) (c :: cs))
    cases hb : (⟨pre ++ tok ++ c :: cs⟩ : String).atEnd ⟨String.utf8Len (pre ++ tok)⟩ with
    | true =>
      have := h.mp hb
      simp at this
    | false => rfl

private lemma extract_helper (pre tok rest : List Char) :
    (⟨pre ++ tok ++ rest⟩ : String).extract ⟨String.utf8Len pre⟩ ⟨String.utf8Len pre + String.utf8Len tok⟩ = ⟨tok⟩ :=
  String.extract_of_valid pre tok rest

private lemma get_helper (pre tok : List Char) (c : Char) (cs : List Char) :
    (⟨pre ++ tok ++ c :: cs⟩ : String).get ⟨String.utf8Len pre + String.utf8Len tok⟩ = c := by
  rw [show String.utf8Len pre + String.utf8Len tok = String.utf8Len (pre ++ tok) from by rw [String.utf8Len_append]]
  rw [String.get_of_valid (pre ++ tok) (c :: cs)]
  simp

private lemma next_helper (pre tok : List Char) (c : Char) (cs : List Char) :
    (⟨pre ++ tok ++ c :: cs⟩ : String).next ⟨String.utf8Len pre + String.utf8Len tok⟩ =
    ⟨String.utf8Len pre + String.utf8Len tok + c.utf8Size⟩ := by
  rw [show String.utf8Len pre + String.utf8Len tok = String.utf8Len (pre ++ tok) from by rw [String.utf8Len_append]]
  rw [String.next_of_valid (pre ++ tok) c cs]

private lemma pos_sub (a b : Nat) : (⟨a⟩ : String.Pos) - ⟨b⟩ = ⟨a - b⟩ := by
  have h : ((⟨a⟩ : String.Pos) - ⟨b⟩).byteIdx = a - b := by
    simp only [HSub.hSub, Sub.sub]
  exact String.Pos.ext h

private lemma splitOnP_go_space (cs : List Char) (acc : List Char) :
    List.splitOnP.go (· == ' ') (' ' :: cs) acc = acc.reverse :: List.splitOnP.go (· == ' ') cs [] := by
  simp [List.splitOnP.go]

private lemma splitOnP_go_nonspace (c : Char) (cs : List Char) (acc : List Char) (hc : c ≠ ' ') :
    List.splitOnP.go (· == ' ') (c :: cs) acc = List.splitOnP.go (· == ' ') cs (c :: acc) := by
  simp [List.splitOnP.go, show (c == ' ') = false from by simp [BEq.beq, hc]]

-- Key: String.splitOnAux relates to List.splitOnP.go
private lemma splitOnAux_helper (pre tok rest : List Char) (r : List String) :
    String.splitOnAux ⟨pre ++ tok ++ rest⟩ " "
      ⟨String.utf8Len pre⟩
      ⟨String.utf8Len pre + String.utf8Len tok⟩
      0 r
    = r.reverse ++ (List.splitOnP.go (· == ' ') rest tok.reverse).map String.mk := by
  induction rest generalizing pre tok r with
  | nil =>
    rw [String.splitOnAux.eq_1]
    rw [atEnd_helper pre tok []]
    simp only [List.isEmpty_nil, ite_true]
    simp only [List.splitOnP.go]
    rw [extract_helper pre tok []]
    simp [List.reverse_cons, List.reverse_reverse]
  | cons c cs ih =>
    rw [String.splitOnAux.eq_1]
    rw [atEnd_helper pre tok (c :: cs)]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [get_helper pre tok c cs]
    by_cases hc : c = ' '
    · subst hc
      simp only [show (' ' == " ".get 0) = true from by native_decide, ite_true]
      rw [next_helper pre tok ' ' cs]
      simp only [show (" " : String).next 0 = ⟨1⟩ from by native_decide]
      simp only [show (" " : String).atEnd ⟨1⟩ = true from by native_decide, ite_true]
      simp only [show (' ' : Char).utf8Size = 1 from by native_decide]
      rw [pos_sub (String.utf8Len pre + String.utf8Len tok + 1) 1]
      simp only [show String.utf8Len pre + String.utf8Len tok + 1 - 1 = String.utf8Len pre + String.utf8Len tok from by omega]
      rw [extract_helper pre tok (' ' :: cs)]
      rw [show (⟨pre ++ tok ++ ' ' :: cs⟩ : String) = ⟨(pre ++ tok ++ [' ']) ++ [] ++ cs⟩ from by simp]
      have hlen1 : String.utf8Len pre + String.utf8Len tok + 1 = String.utf8Len (pre ++ tok ++ [' ']) := by
        simp [String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil,
              show (' ' : Char).utf8Size = 1 from by native_decide]
        omega
      rw [show String.utf8Len pre + String.utf8Len tok + 1 = String.utf8Len (pre ++ tok ++ [' ']) from hlen1]
      have h := ih (pre ++ tok ++ [' ']) [] (⟨tok⟩ :: r)
      simp only [String.utf8Len_nil, Nat.add_zero] at h
      exact h ▸ by
        rw [splitOnP_go_space cs tok.reverse]
        simp [List.reverse_cons, List.reverse_reverse, List.map_cons, List.append_assoc]
    · simp only [show (c == " ".get 0) = false from by
          simp [BEq.beq, hc, show (" " : String).get 0 = ' ' from by native_decide]]
      rw [show (⟨String.utf8Len pre + String.utf8Len tok⟩ : String.Pos) - 0 =
          ⟨String.utf8Len pre + String.utf8Len tok⟩ from ?_]
      · rw [next_helper pre tok c cs]
        rw [show (⟨pre ++ tok ++ c :: cs⟩ : String) = ⟨pre ++ (tok ++ [c]) ++ cs⟩ from by simp [List.append_assoc]]
        rw [show String.utf8Len pre + String.utf8Len tok + c.utf8Size = String.utf8Len pre + String.utf8Len (tok ++ [c]) from by
          simp [String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil]; omega]
        rw [ih pre (tok ++ [c]) r]
        rw [splitOnP_go_nonspace c cs tok.reverse hc]
        simp [List.reverse_append]
      · rw [show (0 : String.Pos) = ⟨0⟩ from rfl]
        rw [pos_sub (String.utf8Len pre + String.utf8Len tok) 0]
        simp

-- Key: String.splitOn " " s = (s.data.splitOn ' ').map String.mk
private lemma string_splitOn_eq_list (s : String) :
    s.splitOn " " = (s.data.splitOn ' ').map String.mk := by
  simp only [String.splitOn, show ((" " : String) == "") = false from by decide]
  simp only [Bool.false_eq_true, ite_false]
  -- Goal: s.splitOnAux " " 0 0 0 [] = (s.data.splitOn ' ').map String.mk
  conv_lhs => rw [show s = ⟨[] ++ [] ++ s.data⟩ from by cases s; simp]
  -- Use splitOnAux_helper with pre = [], tok = [], rest = s.data
  have h := splitOnAux_helper [] [] s.data []
  simp only [String.utf8Len_nil, Nat.add_zero] at h
  exact h ▸ by simp [List.splitOn, List.splitOnP]

-- Key: List.splitOn ' ' l = [l] when ' ' ∉ l
private lemma list_splitOn_no_space (l : List Char) (h : ' ' ∉ l) :
    List.splitOn ' ' l = [l] := by
  induction l with
  | nil => simp [List.splitOn, List.splitOnP_nil]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    have hc : c ≠ ' ' := Ne.symm h.1
    have hcs : ' ' ∉ cs := h.2
    rw [List.splitOn, List.splitOnP_cons]
    simp [show (c == ' ') = false from by simp [BEq.beq, hc]]
    rw [← List.splitOn]
    rw [ih hcs]
    simp [List.modifyHead]

-- Key: List.splitOn ' ' (l1 ++ [' '] ++ l2) = List.splitOn ' ' l1 ++ [l2] when ' ' ∉ l2
private lemma list_splitOn_append_right (l1 l2 : List Char) (h : ' ' ∉ l2) :
    List.splitOn ' ' (l1 ++ [' '] ++ l2) = List.splitOn ' ' l1 ++ [l2] := by
  have hl2 : List.splitOn ' ' l2 = [l2] := list_splitOn_no_space l2 h
  induction l1 with
  | nil =>
    simp [List.splitOn, List.splitOnP_cons, List.splitOnP_nil]
    rw [← List.splitOn]
    rw [hl2]
  | cons c cs ih =>
    simp only [List.cons_append]
    rw [List.splitOn, List.splitOnP_cons]
    by_cases hc : c = ' '
    · subst hc
      simp [List.splitOn, List.splitOnP_cons]
      rw [← List.splitOn]
      rw [show cs ++ ' ' :: l2 = cs ++ [' '] ++ l2 from by simp]
      rw [ih]
      rfl
    · simp only [show (c == ' ') = false from by simp [BEq.beq, hc]]
      simp only [Bool.false_eq_true, ite_false]
      rw [show List.splitOnP (fun x => x == ' ') (cs ++ [' '] ++ l2) = List.splitOn ' ' (cs ++ [' '] ++ l2) from rfl]
      rw [ih]
      cases hlen : List.splitOn ' ' cs with
      | nil =>
        exact absurd hlen (List.splitOnP_ne_nil (· == ' ') cs ∘ (· ▸ rfl))
      | cons head tail =>
        simp only [List.modifyHead, List.cons_append]
        rw [List.splitOn, List.splitOnP_cons]
        simp only [show (c == ' ') = false from by simp [BEq.beq, hc], Bool.false_eq_true, ite_false]
        rw [show List.splitOnP (fun x => x == ' ') cs = List.splitOn ' ' cs from rfl]
        rw [hlen]
        rfl

-- Key: (s ++ " " ++ t).splitOn " " = s.splitOn " " ++ [t] when ' ' ∉ t.data
private lemma string_splitOn_append_sep (s t : String) (h : ' ' ∉ t.data) :
    (s ++ " " ++ t).splitOn " " = s.splitOn " " ++ [t] := by
  rw [string_splitOn_eq_list (s ++ " " ++ t)]
  rw [string_splitOn_eq_list s]
  simp only [String.data_append]
  rw [show s.data ++ " ".data ++ t.data = s.data ++ [' '] ++ t.data from by simp]
  rw [list_splitOn_append_right s.data t.data h]
  simp [List.map_append]

-- Key: ' ' ∉ n.repr.data
private lemma digitChar_ne_space (n : Nat) (hn : n < 10) : n.digitChar ≠ ' ' := by
  interval_cases n <;> decide

private lemma toDigitsCore_no_space (fuel n : Nat) (ds : List Char) (h : ' ' ∉ ds) :
    ' ' ∉ Nat.toDigitsCore 10 fuel n ds := by
  induction fuel generalizing n ds with
  | zero => simp [Nat.toDigitsCore]; exact h
  | succ fuel ih =>
    simp only [Nat.toDigitsCore]
    split_ifs with hlt
    · simp [List.mem_cons]
      constructor
      · intro heq
        exact digitChar_ne_space (n % 10) (Nat.mod_lt n (by norm_num)) heq.symm
      · exact h
    · apply ih
      simp [List.mem_cons]
      constructor
      · intro heq
        exact digitChar_ne_space (n % 10) (Nat.mod_lt n (by norm_num)) heq.symm
      · exact h

private lemma repr_no_space (n : Nat) : ' ' ∉ n.repr.data := by
  simp [Nat.repr, List.asString]
  exact toDigitsCore_no_space (n + 1) n [] (by simp)

-- Key: Impl.implementation n splits to the right list
private lemma impl_splitOn (n : Nat) :
    (Impl.implementation n).splitOn " " = (List.range (n + 1)).map (fun i => i.repr) := by
  induction n with
  | zero =>
    simp [Impl.implementation, List.range, String.join, List.range.loop]
    native_decide
  | succ n ih =>
    rw [impl_succ]
    rw [string_splitOn_append_sep _ _ (repr_no_space (n + 1))]
    rw [ih]
    simp [List.range_succ, List.map_append]

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(n: Nat)
: reference_spec Impl.implementation n :=
  ⟨Impl.implementation n, rfl, by
    constructor
    · rw [impl_splitOn]
      simp [List.length_map, List.length_range]
    · intro i hi
      rw [impl_splitOn]
      simp [List.getElem_map, List.getElem_range, hi]⟩




-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  obtain ⟨result, heq, hlen, hget⟩ := reference_correctness n
  change Impl.implementation n = result at heq
  rw [heq]
  refine ⟨hlen, ?_⟩
  intro i hi
  have h := hget i (by omega)
  rw [getElem!_pos _ i hi] at h
  exact h

end Proof

end P015
