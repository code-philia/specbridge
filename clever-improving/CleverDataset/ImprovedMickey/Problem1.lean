import CleverImports

/-
Function: def separate_paren_groups(paren_string: str) -> List[str]

Ignore all characters except '(' and ')'. The remaining parentheses must be balanced.
Return the top-level groups in input order, ending each group when its opening parenthesis
is matched. A single group gives a one-element list, and no parentheses gives an empty list.
-/

namespace P001

namespace Spec

def precondition (paren_string : String) : Prop :=
  balanced_paren_non_computable
    ((paren_string.toList.filter (fun c => c = '(' ∨ c = ')')).asString)
    '(' ')'

def postcondition
    (paren_string : String)
    (h_pre : precondition paren_string)
    (implementation :
      (paren_string : String) →
      (h_pre : precondition paren_string) →
      List String)
    (result : List String) : Prop :=
  let filtered :=
    (paren_string.toList.filter (fun c => c = '(' ∨ c = ')')).asString
  let reconstruct (xs : List String) := xs.foldl (· ++ ·) ""
  let valid_piece (s : String) :=
    balanced_paren_non_computable s '(' ')' ∧ count_paren_groups s = 1
  reconstruct result = filtered ∧ ∀ s ∈ result, valid_piece s

def problem_spec
    (implementation : String → List String)
    (paren_string : String) : Prop :=
  ∀ h_pre : precondition paren_string,
    postcondition paren_string h_pre
      (fun paren_string _ => implementation paren_string)
      (implementation paren_string)

end Spec

namespace Impl

def implementation (paren_string : String) : List String :=
  let filtered := paren_string.toList.filter (fun c => c = '(' ∨ c = ')')
  let rec aux (cs : List Char) (cur : List Char) (balance : Int)
      (acc : List String) : List String :=
    match cs with
    | [] => acc.reverse
    | c :: rest =>
        let new_cur := cur ++ [c]
        let new_balance := if c = '(' then balance + 1 else balance - 1
        if new_balance = 0 then
          aux rest [] 0 (new_cur.asString :: acc)
        else
          aux rest new_cur new_balance acc
  aux filtered [] 0 []

end Impl

namespace Proof

private def reference_spec
-- function signature
(impl: String → List String)
-- inputs
(paren_string: String) :=
-- spec
let paren_string_filtered := (paren_string.toList.filter (fun c => c == '(' ∨  c == ')')).asString;
let spec (result_list: List String) :=
balanced_paren_non_computable paren_string_filtered '(' ')' →
-- concat of result is input_filtered
(result_list.foldl (· ++ ·) "" = paren_string_filtered) ∧
-- each item in result is balanced and has only one group
(∀ str ∈ result_list, balanced_paren_non_computable str '(' ')' ∧ count_paren_groups str = 1);
-- program terminates
∃ result, impl paren_string = result ∧
-- return value satisfies spec
spec result


-- Helper lemmas for the proof

private lemma asString_not_empty (c : Char) (rest : List Char) :
    ¬(c :: rest).asString.isEmpty := by
  simp [List.asString, String.isEmpty_iff]
  intro h; have := congr_arg String.data h; simp at this

private lemma asString_drop_one (c : Char) (rest : List Char) :
    (c :: rest).asString.drop 1 = rest.asString := by
  rw [String.drop_eq]; simp [List.asString]

private lemma asString_get_zero (c : Char) (rest : List Char) :
    (c :: rest).asString.get! 0 = c := by
  rw [String.get!_eq_get]
  simp [List.asString, String.get, String.utf8GetAux]

private lemma count_paren_groups_helper_step (c : Char) (rest : List Char) (num_open : Int) (num_groups : Nat) :
    count_paren_groups_helper (c :: rest).asString num_open num_groups =
    (if c = '(' then count_paren_groups_helper rest.asString (num_open + 1) num_groups
     else if c = ')' then count_paren_groups_helper rest.asString (num_open - 1) (if num_open = 1 then num_groups + 1 else num_groups)
     else count_paren_groups_helper rest.asString num_open num_groups) := by
  conv_lhs => rw [count_paren_groups_helper]
  rw [show (c :: rest).asString.isEmpty = false from by simp [asString_not_empty]]
  rw [asString_get_zero, asString_drop_one]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

private lemma count_paren_groups_helper_nil (num_open : Int) (num_groups : Nat) :
    count_paren_groups_helper "" num_open num_groups = num_groups := by
  rw [count_paren_groups_helper]; simp [String.isEmpty]

private lemma count_groups_no_increment (cs : List Char) (num_open : Int) (num_groups : Nat)
    (hpos : ∀ i ≤ cs.length, num_open + (cs.take i).count '(' - (cs.take i).count ')' > 0) :
    count_paren_groups_helper cs.asString num_open num_groups = num_groups := by
  induction cs generalizing num_open num_groups with
  | nil => simp [List.asString, count_paren_groups_helper_nil]
  | cons c rest ih =>
    rw [count_paren_groups_helper_step]
    have hc_pos : num_open > 0 := by
      have := hpos 0 (by simp); simp at this; exact this
    split_ifs with h1 h2 h3
    · apply ih; intro i hi; have hh := hpos (i + 1) (by simp; omega); simp [h1] at hh; omega
    · exfalso; have hh := hpos 1 (by simp); simp [h2] at hh; omega
    · apply ih; intro i hi; have hh := hpos (i + 1) (by simp; omega); simp [h2] at hh; omega
    · apply ih; intro i hi; have hh := hpos (i + 1) (by simp; omega); simp at hh; simp [h1, h2] at hh; omega

private lemma group_count_helper_case2 (c : Char) (rest : List Char) (num_open : Int)
    (h2 : c = ')')
    (h3 : num_open = 1)
    (hB : ∀ i, 0 < i → i ≤ (c :: rest).length → num_open + ((c :: rest).take i).count '(' - ((c :: rest).take i).count ')' > 0) :
    False := by
  have hh := hB 1 (by simp) (by simp)
  simp [h2, h3] at hh

private lemma group_count_helper (cur : List Char) (num_open : Int) (num_groups : Nat)
    (hA : num_open + (cur.count '(' : Int) - (cur.count ')' : Int) = 1)
    (hB : ∀ i, 0 < i → i ≤ cur.length → num_open + (cur.take i).count '(' - (cur.take i).count ')' > 0)
    (hC : num_open ≥ 0) :
    count_paren_groups_helper (cur ++ [')']).asString num_open num_groups = num_groups + 1 := by
  induction cur generalizing num_open num_groups with
  | nil =>
    simp at hA; subst hA
    rw [show ([] ++ [')'] : List Char).asString = ")" from by simp [List.asString]]
    rw [show ")" = ([')'] : List Char).asString from by simp [List.asString]]
    rw [count_paren_groups_helper_step]
    simp
    rw [show ([]: List Char).asString = "" from by simp [List.asString]]
    rw [count_paren_groups_helper_nil]
  | cons c rest ih =>
    rw [show (c :: rest ++ [')']).asString = (c :: (rest ++ [')'])).asString from by simp [List.asString]]
    rw [count_paren_groups_helper_step]
    split_ifs with h1 h2 h3
    · exact ih (num_open + 1) num_groups
        (by simp [h1] at hA ⊢; omega)
        (fun i hi_pos hi => by have := hB (i + 1) (by omega) (by simp; omega); simp [h1] at this; omega)
        (by omega)
    · exact (group_count_helper_case2 c rest num_open h2 h3 hB).elim
    · have hno_pos : num_open > 1 := by
        have hh := hB 1 (by simp) (by simp); simp [h2] at hh; exact hh
      exact ih (num_open - 1) num_groups
        (by simp [h2] at hA ⊢; omega)
        (fun i hi_pos hi => by have := hB (i + 1) (by omega) (by simp; omega); simp [h2] at this; omega)
        (by linarith)
    · exact ih num_open num_groups
        (by simp [h1, h2] at hA ⊢; omega)
        (fun i hi_pos hi => by have := hB (i + 1) (by omega) (by simp; omega); simp at this; simp [h1, h2] at this; omega)
        (by omega)

private lemma group_balanced (cur : List Char)
    (hA : (1 : Int) = (cur.count '(' : Int) - (cur.count ')' : Int))
    (hB : ∀ i, 0 < i → i ≤ cur.length → (cur.take i).count '(' > (cur.take i).count ')') :
    balanced_paren_non_computable (cur ++ [')']).asString '(' ')' := by
  unfold balanced_paren_non_computable
  simp only [List.asString, String.toList]
  constructor
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i ≤ cur.length
    · rw [List.take_append_of_le_length h]
      by_cases h0 : i = 0
      · simp [h0]
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero h0
        have := hB i hi_pos h; omega
    · push_neg at h
      have hi_eq : i = cur.length + 1 := by omega
      subst hi_eq
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp [List.count_append]; omega
  · simp [List.count_append]; omega

private lemma group_count_one (cur : List Char)
    (hA : (1 : Int) = (cur.count '(' : Int) - (cur.count ')' : Int))
    (hB : ∀ i, 0 < i → i ≤ cur.length → (cur.take i).count '(' > (cur.take i).count ')') :
    count_paren_groups (cur ++ [')']).asString = 1 := by
  simp [count_paren_groups]
  exact group_count_helper cur 0 0
    (by omega)
    (fun i hi_pos hi => by have := hB i hi_pos hi; omega)
    (by omega)

-- String equality helper
private lemma asString_cons_eq (cur : List Char) (c : Char) (rest : List Char) :
    ({ data := cur ++ [c] } : String) ++ { data := rest } = { data := cur } ++ { data := c :: rest } := by
  show String.mk ((cur ++ [c]) ++ rest) = String.mk (cur ++ c :: rest)
  congr 1; simp [List.append_assoc]

-- returns_to_balance: the balance after processing cs equals 0
private def returns_to_balance (cs : List Char) (balance : Int) : Prop :=
  balance + (cs.count '(' : Int) - (cs.count ')' : Int) = 0

private lemma rtb_cons_open (rest : List Char) (balance : Int)
    (h : returns_to_balance ('(' :: rest) balance) :
    returns_to_balance rest (balance + 1) := by
  simp [returns_to_balance, List.count] at *; omega

private lemma rtb_cons_close (rest : List Char) (balance : Int)
    (h : returns_to_balance (')' :: rest) balance) :
    returns_to_balance rest (balance - 1) := by
  simp [returns_to_balance, List.count] at *; omega

-- The concat invariant for Impl.implementation.aux
private lemma aux_concat_inv (cs : List Char)
    (hparen : ∀ c ∈ cs, c = '(' ∨ c = ')') :
    ∀ (cur : List Char) (balance : Int) (acc : List String),
    returns_to_balance cs balance →
    (balance = 0 → cur = []) →
    (Impl.implementation.aux cs cur balance acc).foldl (· ++ ·) "" =
    acc.reverse.foldl (· ++ ·) "" ++ cur.asString ++ cs.asString := by
  induction cs with
  | nil =>
    intro cur balance acc h hcur
    simp [returns_to_balance] at h
    have := hcur h; subst this
    simp [Impl.implementation.aux, List.asString]
  | cons c rest ih =>
    intro cur balance acc h hcur
    have hc : c = '(' ∨ c = ')' := hparen c List.mem_cons_self
    have hparen_rest : ∀ c ∈ rest, c = '(' ∨ c = ')' :=
      fun c hc => hparen c (List.mem_cons_of_mem _ hc)
    simp only [Impl.implementation.aux]
    rcases hc with rfl | rfl
    · -- c = '('
      simp only [if_true]
      split_ifs with h2
      · -- balance + 1 = 0
        have hrtb : returns_to_balance rest 0 := by
          have := rtb_cons_open rest balance h; simp [returns_to_balance] at *; omega
        rw [ih hparen_rest _ _ _ hrtb (fun _ => rfl)]
        rw [List.reverse_cons, List.foldl_append]
        simp [List.asString]
        rw [String.append_assoc, String.append_assoc]
        congr 1
        exact asString_cons_eq cur '(' rest
      · -- balance + 1 ≠ 0
        have hrtb : returns_to_balance rest (balance + 1) := rtb_cons_open rest balance h
        rw [ih hparen_rest _ _ _ hrtb (fun hb => absurd hb h2)]
        rw [String.append_assoc, String.append_assoc]
        congr 1
        exact asString_cons_eq cur '(' rest
    · -- c = ')'
      simp only [show ¬(')' = '(') from by decide, if_false]
      split_ifs with h3
      · -- balance - 1 = 0
        have hrtb : returns_to_balance rest 0 := by
          have := rtb_cons_close rest balance h; simp [returns_to_balance] at *; omega
        rw [ih hparen_rest _ _ _ hrtb (fun _ => rfl)]
        rw [List.reverse_cons, List.foldl_append]
        simp [List.asString]
        rw [String.append_assoc, String.append_assoc]
        congr 1
        exact asString_cons_eq cur ')' rest
      · -- balance - 1 ≠ 0
        have hrtb : returns_to_balance rest (balance - 1) := rtb_cons_close rest balance h
        rw [ih hparen_rest _ _ _ hrtb (fun hb => absurd hb h3)]
        rw [String.append_assoc, String.append_assoc]
        congr 1
        exact asString_cons_eq cur ')' rest

-- The main invariant about Impl.implementation.aux
-- When called with the right conditions, all elements of the result are balanced with one group
private lemma aux_groups_good (cs : List Char) : ∀ (cur : List Char) (balance : Int) (acc : List String),
    balance = (cur.count '(' : Int) - (cur.count ')' : Int) →
    (∀ i, 0 < i → i ≤ cur.length → (cur.take i).count '(' > (cur.take i).count ')') →
    balance ≥ 0 →
    (∀ s ∈ acc, balanced_paren_non_computable s '(' ')' ∧ count_paren_groups s = 1) →
    (∀ c ∈ cs, c = '(' ∨ c = ')') →
    (∀ i ≤ cs.length, balance + (cs.take i).count '(' - (cs.take i).count ')' ≥ 0) →
    balance + (cs.count '(' : Int) - (cs.count ')' : Int) = 0 →
    ∀ s ∈ (Impl.implementation.aux cs cur balance acc), balanced_paren_non_computable s '(' ')' ∧ count_paren_groups s = 1 := by
  induction cs with
  | nil =>
    intro cur balance acc hA hB hC hD hE hF hG s hs
    simp [Impl.implementation.aux] at hs
    exact hD s hs
  | cons c rest ih =>
    intro cur balance acc hA hB hC hD hE hF hG s hs
    have hc : c = '(' ∨ c = ')' := hE c List.mem_cons_self
    have hE_rest : ∀ c ∈ rest, c = '(' ∨ c = ')' := fun c hc => hE c (List.mem_cons_of_mem _ hc)
    simp only [Impl.implementation.aux] at hs
    rcases hc with rfl | rfl
    · -- c = '('
      simp only [if_true] at hs
      split_ifs at hs with h2
      · -- balance + 1 = 0: impossible since balance ≥ 0
        omega
      · -- balance + 1 ≠ 0
        apply ih (cur ++ ['(']) (balance + 1) acc _ _ _ hD hE_rest _ _ s hs
        · simp [List.count_append, hA]; omega
        · intro i hi_pos hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases h : i ≤ cur.length
          · rw [List.take_append_of_le_length h]
            exact hB i hi_pos h
          · push_neg at h
            have hi_eq : i = cur.length + 1 := by omega
            subst hi_eq
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [List.count_append]
            have := hF 0 (by simp); simp at this
            omega
        · omega
        · intro i hi
          have := hF (i + 1) (by simp; omega)
          simp at this; omega
        · simp at hG ⊢; omega
    · -- c = ')'
      simp only [show ¬(')' = '(') from by decide, if_false] at hs
      split_ifs at hs with h3
      · -- balance - 1 = 0: emit group (cur ++ [')']).asString
        apply ih [] 0 ((cur ++ [')']).asString :: acc) _ _ _ _ hE_rest _ _ s hs
        · simp [List.count_append]
        · intro i hi_pos hi; simp at hi; omega
        · omega
        · intro s' hs'
          simp at hs'
          rcases hs' with rfl | hs'
          · constructor
            · apply group_balanced
              · omega
              · exact hB
            · apply group_count_one
              · omega
              · exact hB
          · exact hD s' hs'
        · intro i hi
          have := hF (i + 1) (by simp; omega)
          simp at this; omega
        · simp at hG ⊢; omega
      · -- balance - 1 ≠ 0
        have hno_pos : balance > 1 := by
          have := hF 1 (by simp); simp at this; omega
        apply ih (cur ++ [')']) (balance - 1) acc _ _ _ hD hE_rest _ _ s hs
        · simp [List.count_append, hA]; omega
        · intro i hi_pos hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases h : i ≤ cur.length
          · rw [List.take_append_of_le_length h]
            exact hB i hi_pos h
          · push_neg at h
            have hi_eq : i = cur.length + 1 := by omega
            subst hi_eq
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [List.count_append]
            omega
        · linarith
        · intro i hi
          have := hF (i + 1) (by simp; omega)
          simp at this; omega
        · simp at hG ⊢; omega

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(paren_string: String)
: reference_spec Impl.implementation paren_string := by
  simp only [reference_spec]
  refine ⟨Impl.implementation paren_string, rfl, ?_⟩
  intro h_balanced
  -- The filtered string
  let filtered := paren_string.toList.filter (fun c => c == '(' ∨ c == ')')
  -- The result is Impl.implementation.aux filtered [] 0 []
  have himpl : Impl.implementation paren_string = Impl.implementation.aux filtered [] 0 [] := by
    simp [Impl.implementation, filtered]
  -- Helper: all chars in filtered are '(' or ')'
  have hparen : ∀ c ∈ filtered, c = '(' ∨ c = ')' := by
    intro c hc
    simp [filtered, List.mem_filter] at hc
    exact hc.2
  -- Helper: filtered is balanced (returns to balance 0)
  have hrtb : returns_to_balance filtered 0 := by
    simp only [returns_to_balance]
    simp only [balanced_paren_non_computable] at h_balanced
    obtain ⟨_, h2⟩ := h_balanced
    simp only [List.asString, String.toList] at h2
    have heq : paren_string.data.filter (fun c => decide ((c == '(') = true ∨ (c == ')') = true)) =
               paren_string.data.filter (fun c => c == '(' ∨ c == ')') := by
      simp [beq_iff_eq, Bool.decide_or]
    rw [heq] at h2
    simp only [String.toList, filtered]
    omega
  -- Helper: prefix balanced condition
  have hprefix : ∀ j ≤ filtered.length, (0 : Int) + (filtered.take j).count '(' - (filtered.take j).count ')' ≥ 0 := by
    intro j hj
    simp only [balanced_paren_non_computable] at h_balanced
    obtain ⟨h1, _⟩ := h_balanced
    simp only [List.asString, String.toList] at h1
    have heq : paren_string.data.filter (fun c => decide ((c == '(') = true ∨ (c == ')') = true)) =
               paren_string.data.filter (fun c => c == '(' ∨ c == ')') := by
      simp [beq_iff_eq, Bool.decide_or]
    have hlen : (paren_string.data.filter (fun c => decide ((c == '(') = true ∨ (c == ')') = true))).length =
                (paren_string.data.filter (fun c => c == '(' ∨ c == ')')).length := by
      rw [heq]
    simp only [String.toList, filtered] at hj ⊢
    rw [← hlen] at hj
    have := h1 j hj
    rw [heq] at this
    omega
  constructor
  · -- Part 1: concatenation of result equals filtered string
    rw [himpl]
    have := aux_concat_inv filtered hparen [] 0 [] hrtb (fun _ => rfl)
    simp only [List.asString] at this ⊢
    rw [this]
    simp [filtered, beq_iff_eq, Bool.decide_or, String.toList]
  · -- Part 2: each element is balanced with one group
    rw [himpl]
    intro str hstr
    exact aux_groups_good filtered [] 0 []
      (by simp [List.count_append])
      (fun i hi_pos hi => by simp at hi; omega)
      (by omega)
      (fun s hs => by simp at hs)
      hparen
      (by intro i hi; have := hprefix i hi; simp at this ⊢; omega)
      (by have := hrtb; simp [returns_to_balance] at this ⊢; omega)
      str hstr




theorem correctness (paren_string : String) :
    Spec.problem_spec Impl.implementation paren_string := by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness paren_string
  have hfiltered : (paren_string.toList.filter (fun c => c == '(' ∨ c == ')')) =
      paren_string.toList.filter (fun c => c = '(' ∨ c = ')') := by
    simp only [beq_iff_eq]
  rw [← heq] at hspec
  simpa only [Spec.postcondition, hfiltered] using
    hspec (by simpa only [Spec.precondition, hfiltered] using h_pre)

end Proof

end P001
