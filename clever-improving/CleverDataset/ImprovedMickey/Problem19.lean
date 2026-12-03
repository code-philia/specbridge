import CleverImports

/-
Function: def sort_numbers(numbers: str) -> str

Input is a nonempty sequence of number words separated by single spaces, with no leading or trailing spaces.
Valid choices are 'zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight' and 'nine'.
Return the same words, including duplicates, sorted by numerical value from smallest to largest
and joined by single spaces.
-/

namespace P019

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : String) : Prop :=
  let word_to_number_map : String → Int := fun word =>
    match word with
    | "zero" => 0
    | "one" => 1
    | "two" => 2
    | "three" => 3
    | "four" => 4
    | "five" => 5
    | "six" => 6
    | "seven" => 7
    | "eight" => 8
    | "nine" => 9
    | _ => -1
  let is_sorted_asc : List Int → Bool := fun numbers =>
    let rec helper : List Int → Bool → Bool := fun numbers sorted =>
      match numbers with
      | [] => sorted
      | [x] => sorted
      | x :: y :: rest =>
          if x <= y then
            helper (y :: rest) true
          else
            false
    helper numbers true
  let numbers_split := numbers.splitOn " "
  let numbers_mapped :=
    numbers_split.map word_to_number_map
  -- Precondition
  ¬ -1 ∈ numbers_mapped

def postcondition
    (numbers : String)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : String) →
      (h_pre : precondition numbers) →
      String)
    (result : String) : Prop :=
  let word_to_number_map : String → Int := fun word =>
    match word with
    | "zero" => 0
    | "one" => 1
    | "two" => 2
    | "three" => 3
    | "four" => 4
    | "five" => 5
    | "six" => 6
    | "seven" => 7
    | "eight" => 8
    | "nine" => 9
    | _ => -1
  let is_sorted_asc : List Int → Bool := fun numbers =>
    let rec helper : List Int → Bool → Bool := fun numbers sorted =>
      match numbers with
      | [] => sorted
      | [x] => sorted
      | x :: y :: rest =>
          if x <= y then
            helper (y :: rest) true
          else
            false
    helper numbers true
  let numbers_split := numbers.splitOn " "
  let numbers_mapped :=
    numbers_split.map word_to_number_map
  -- Precondition
  let result_split := result.splitOn " "
    let result_mapped :=
      result_split.map word_to_number_map
    -- output has same length
    result_split.length = numbers_split.length
    ∧
    -- same multiset
    numbers_mapped.isPerm result_mapped = true
    ∧
    -- sorted
    is_sorted_asc result_mapped = true

def problem_spec
    (implementation : String → String)
    (numbers : String) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: String) : String :=
let word_to_number_map : String → Int := fun word =>
  match word with
  | "zero" => 0
  | "one" => 1
  | "two" => 2
  | "three" => 3
  | "four" => 4
  | "five" => 5
  | "six" => 6
  | "seven" => 7
  | "eight" => 8
  | "nine" => 9
  | _ => -1;
let number_to_word_map : Int → String := fun number =>
  match number with
  | 0 => "zero"
  | 1 => "one"
  | 2 => "two"
  | 3 => "three"
  | 4 => "four"
  | 5 => "five"
  | 6 => "six"
  | 7 => "seven"
  | 8 => "eight"
  | 9 => "nine"
  | _ => "invalid";
let numbers_split := numbers.splitOn " ";
let numbers_mapped_to_numbers := numbers_split.map word_to_number_map;
let sorted_numbers := numbers_mapped_to_numbers.mergeSort;
let sorted_numbers_mapped_to_words := sorted_numbers.map number_to_word_map;
let join: List String → String := fun words =>
  let head := words.head!;
  let tail := words.drop 1;
  tail.foldl (fun acc word => acc ++ " " ++ word) head;
join sorted_numbers_mapped_to_words

end Impl

namespace Proof

private lemma pos_sub' (a b : Nat) : (⟨a⟩ : String.Pos) - ⟨b⟩ = ⟨a - b⟩ := by
  have h : ((⟨a⟩ : String.Pos) - ⟨b⟩).byteIdx = a - b := by simp only [HSub.hSub, Sub.sub]
  exact String.Pos.ext h

private lemma atEnd_helper' (pre tok rest : List Char) :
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
    | true => have := h.mp hb; simp at this
    | false => rfl

private lemma extract_helper' (pre tok rest : List Char) :
    (⟨pre ++ tok ++ rest⟩ : String).extract ⟨String.utf8Len pre⟩ ⟨String.utf8Len pre + String.utf8Len tok⟩ = ⟨tok⟩ :=
  String.extract_of_valid pre tok rest

private lemma get_helper' (pre tok : List Char) (c : Char) (cs : List Char) :
    (⟨pre ++ tok ++ c :: cs⟩ : String).get ⟨String.utf8Len pre + String.utf8Len tok⟩ = c := by
  rw [show String.utf8Len pre + String.utf8Len tok = String.utf8Len (pre ++ tok) from by rw [String.utf8Len_append]]
  rw [String.get_of_valid (pre ++ tok) (c :: cs)]
  simp

private lemma next_helper' (pre tok : List Char) (c : Char) (cs : List Char) :
    (⟨pre ++ tok ++ c :: cs⟩ : String).next ⟨String.utf8Len pre + String.utf8Len tok⟩ =
    ⟨String.utf8Len pre + String.utf8Len tok + c.utf8Size⟩ := by
  rw [show String.utf8Len pre + String.utf8Len tok = String.utf8Len (pre ++ tok) from by rw [String.utf8Len_append]]
  rw [String.next_of_valid (pre ++ tok) c cs]

private lemma splitOnAux_helper' (pre tok rest : List Char) (r : List String) :
    String.splitOnAux ⟨pre ++ tok ++ rest⟩ " "
      ⟨String.utf8Len pre⟩
      ⟨String.utf8Len pre + String.utf8Len tok⟩
      0 r
    = r.reverse ++ (List.splitOnP.go (· == ' ') rest tok.reverse).map String.mk := by
  induction rest generalizing pre tok r with
  | nil =>
    rw [String.splitOnAux.eq_1]
    rw [atEnd_helper' pre tok []]
    simp only [List.isEmpty_nil, ite_true]
    simp only [List.splitOnP.go]
    rw [extract_helper' pre tok []]
    simp [List.reverse_cons, List.reverse_reverse]
  | cons c cs ih =>
    rw [String.splitOnAux.eq_1]
    rw [atEnd_helper' pre tok (c :: cs)]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [get_helper' pre tok c cs]
    by_cases hc : c = ' '
    · subst hc
      simp only [show (' ' == " ".get 0) = true from by native_decide, ite_true]
      rw [next_helper' pre tok ' ' cs]
      simp only [show (" " : String).next 0 = ⟨1⟩ from by native_decide]
      simp only [show (" " : String).atEnd ⟨1⟩ = true from by native_decide, ite_true]
      simp only [show (' ' : Char).utf8Size = 1 from by native_decide]
      rw [pos_sub' (String.utf8Len pre + String.utf8Len tok + 1) 1]
      simp only [show String.utf8Len pre + String.utf8Len tok + 1 - 1 = String.utf8Len pre + String.utf8Len tok from by omega]
      rw [extract_helper' pre tok (' ' :: cs)]
      rw [show (⟨pre ++ tok ++ ' ' :: cs⟩ : String) = ⟨(pre ++ tok ++ [' ']) ++ [] ++ cs⟩ from by simp]
      have hlen1 : String.utf8Len pre + String.utf8Len tok + 1 = String.utf8Len (pre ++ tok ++ [' ']) := by
        simp [String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil,
              show (' ' : Char).utf8Size = 1 from by native_decide]
        omega
      rw [show String.utf8Len pre + String.utf8Len tok + 1 = String.utf8Len (pre ++ tok ++ [' ']) from hlen1]
      have h := ih (pre ++ tok ++ [' ']) [] (⟨tok⟩ :: r)
      simp only [String.utf8Len_nil, Nat.add_zero] at h
      exact h ▸ by
        simp [List.splitOnP.go, List.reverse_cons, List.reverse_reverse, List.map_cons, List.append_assoc]
    · simp only [show (c == " ".get 0) = false from by
          simp [BEq.beq, hc, show (" " : String).get 0 = ' ' from by native_decide]]
      rw [show (⟨String.utf8Len pre + String.utf8Len tok⟩ : String.Pos) - 0 =
          ⟨String.utf8Len pre + String.utf8Len tok⟩ from ?_]
      · rw [next_helper' pre tok c cs]
        rw [show (⟨pre ++ tok ++ c :: cs⟩ : String) = ⟨pre ++ (tok ++ [c]) ++ cs⟩ from by simp [List.append_assoc]]
        rw [show String.utf8Len pre + String.utf8Len tok + c.utf8Size = String.utf8Len pre + String.utf8Len (tok ++ [c]) from by
          simp [String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil]; omega]
        rw [ih pre (tok ++ [c]) r]
        simp [List.splitOnP.go, show (c == ' ') = false from by simp [BEq.beq, hc], List.reverse_append]
      · rw [show (0 : String.Pos) = ⟨0⟩ from rfl]
        rw [pos_sub' (String.utf8Len pre + String.utf8Len tok) 0]
        simp

private lemma string_splitOn_eq_list' (s : String) :
    s.splitOn " " = (s.data.splitOn ' ').map String.mk := by
  simp only [String.splitOn, show ((" " : String) == "") = false from by decide]
  simp only [Bool.false_eq_true, ite_false]
  conv_lhs => rw [show s = ⟨[] ++ [] ++ s.data⟩ from by cases s; simp]
  have h := splitOnAux_helper' [] [] s.data []
  simp only [String.utf8Len_nil, Nat.add_zero] at h
  exact h ▸ by simp [List.splitOn, List.splitOnP]

private lemma list_splitOn_no_space' (l : List Char) (h : ' ' ∉ l) :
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

private lemma list_splitOn_append_right' (l1 l2 : List Char) (h : ' ' ∉ l2) :
    List.splitOn ' ' (l1 ++ [' '] ++ l2) = List.splitOn ' ' l1 ++ [l2] := by
  have hl2 : List.splitOn ' ' l2 = [l2] := list_splitOn_no_space' l2 h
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

private lemma string_splitOn_append_sep' (s t : String) (h : ' ' ∉ t.data) :
    (s ++ " " ++ t).splitOn " " = s.splitOn " " ++ [t] := by
  rw [string_splitOn_eq_list' (s ++ " " ++ t)]
  rw [string_splitOn_eq_list' s]
  simp only [String.data_append]
  rw [show s.data ++ " ".data ++ t.data = s.data ++ [' '] ++ t.data from by simp]
  rw [list_splitOn_append_right' s.data t.data h]
  simp [List.map_append]

-- The join function used in implementation
private def myJoin : List String → String
  | [] => ""
  | head :: tail => tail.foldl (fun acc word => acc ++ " " ++ word) head

private lemma foldl_append' (a b : String) (t : List String) :
    t.foldl (fun acc word => acc ++ " " ++ word) (a ++ b) =
    a ++ t.foldl (fun acc word => acc ++ " " ++ word) b := by
  induction t generalizing a b with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl]
    rw [show a ++ b ++ " " ++ h = a ++ (b ++ " " ++ h) from by simp [String.append_assoc]]
    rw [ih]

private lemma myJoin_cons_cons' (h h2 : String) (t : List String) :
    myJoin (h :: h2 :: t) = h ++ " " ++ myJoin (h2 :: t) := by
  simp only [myJoin, List.foldl]
  rw [show h ++ " " ++ h2 = h ++ (" " ++ h2) from by simp [String.append_assoc]]
  rw [foldl_append']
  rw [foldl_append']
  simp [String.append_assoc]

-- Key: (s ++ " " ++ t).splitOn " " = [s] ++ t.splitOn " " when ' ' ∉ s.data
private lemma string_splitOn_prepend_sep' (s t : String) (h : ' ' ∉ s.data) :
    (s ++ " " ++ t).splitOn " " = [s] ++ t.splitOn " " := by
  rw [string_splitOn_eq_list' (s ++ " " ++ t)]
  rw [string_splitOn_eq_list' t]
  simp only [String.data_append]
  rw [show s.data ++ " ".data ++ t.data = s.data ++ [' '] ++ t.data from by simp]
  -- Use splitOnP_first: (xs ++ sep :: as).splitOnP p = xs :: as.splitOnP p
  -- when ∀ x ∈ xs, ¬p x and p sep
  have hfirst : List.splitOnP (· == ' ') (s.data ++ [' '] ++ t.data) =
      s.data :: List.splitOnP (· == ' ') t.data := by
    rw [show s.data ++ [' '] ++ t.data = s.data ++ ' ' :: t.data from by simp]
    apply List.splitOnP_first
    · intro x hx
      simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
      intro heq
      exact h (heq ▸ hx)
    · simp
  -- List.splitOn ' ' = List.splitOnP (· == ' ') by definition
  show List.map String.mk (List.splitOnP (· == ' ') (s.data ++ [' '] ++ t.data)) =
      [s] ++ List.map String.mk (List.splitOnP (· == ' ') t.data)
  rw [hfirst]
  simp [List.map_cons]

-- Key: (myJoin xs).splitOn " " = xs when no element contains ' ' and xs ≠ []
private lemma splitOn_myJoin' (xs : List String) (hne : xs ≠ []) (hno_space : ∀ s ∈ xs, ' ' ∉ s.data) :
    (myJoin xs).splitOn " " = xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [myJoin]
      rw [string_splitOn_eq_list']
      have hx : ' ' ∉ x.data := hno_space x List.mem_cons_self
      rw [list_splitOn_no_space' x.data hx]
      simp
    | cons x2 xs2 =>
      rw [myJoin_cons_cons']
      have hx : ' ' ∉ x.data := hno_space x List.mem_cons_self
      have hrest : ∀ s ∈ x2 :: xs2, ' ' ∉ s.data := fun s hs =>
        hno_space s (List.mem_cons_of_mem x hs)
      rw [string_splitOn_prepend_sep' x (myJoin (x2 :: xs2)) hx]
      rw [ih (List.cons_ne_nil _ _) hrest]
      simp

-- Key: s.splitOn " " ≠ []
private lemma splitOn_ne_nil' (s : String) : s.splitOn " " ≠ [] := by
  rw [string_splitOn_eq_list']
  intro h
  simp at h
  exact List.splitOnP_ne_nil (· == ' ') s.data h

-- Helper: word_to_number_map (number_to_word_map n) = n for valid n
private def w2n' : String → Int := fun word =>
  match word with
  | "zero" => 0 | "one" => 1 | "two" => 2 | "three" => 3 | "four" => 4
  | "five" => 5 | "six" => 6 | "seven" => 7 | "eight" => 8 | "nine" => 9
  | _ => -1

private def n2w' : Int → String := fun number =>
  match number with
  | 0 => "zero" | 1 => "one" | 2 => "two" | 3 => "three" | 4 => "four"
  | 5 => "five" | 6 => "six" | 7 => "seven" | 8 => "eight" | 9 => "nine"
  | _ => "invalid"

-- The range of w2n' is {-1, 0, ..., 9}
private lemma w2n_range (word : String) :
    w2n' word = 0 ∨ w2n' word = 1 ∨ w2n' word = 2 ∨ w2n' word = 3 ∨ w2n' word = 4 ∨
    w2n' word = 5 ∨ w2n' word = 6 ∨ w2n' word = 7 ∨ w2n' word = 8 ∨ w2n' word = 9 ∨
    w2n' word = -1 := by
  simp only [w2n']
  split <;> simp

-- w2n' (n2w' n) = n for n ∈ {0,...,9}
private lemma w2n_n2w_of_valid (n : Int)
    (hval : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
            n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) : w2n' (n2w' n) = n := by
  rcases hval with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w2n', n2w']

-- n2w' produces words with no space for n ∈ {0,...,9}
private lemma n2w_no_space_of_valid (n : Int)
    (hval : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
            n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) : ' ' ∉ (n2w' n).data := by
  rcases hval with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [n2w']

-- If n ≠ -1 and n is in the range of w2n', then n ∈ {0,...,9}
private lemma w2n_range_ne_neg1 (n : Int) (h : n ≠ -1)
    (hrange : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
              n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = -1) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
    n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
  rcases hrange with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|hm1
  all_goals (first | exact Or.inl ‹_› | exact Or.inr (Or.inl ‹_›) |
             exact Or.inr (Or.inr (Or.inl ‹_›)) |
             exact Or.inr (Or.inr (Or.inr (Or.inl ‹_›))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ‹_›)))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ‹_›))))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ‹_›)))))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ‹_›))))))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ‹_›)))))))) |
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ‹_›)))))))) |
             (exfalso; exact h hm1))

theorem correctness
(numbers: String)
: Spec.problem_spec Impl.implementation numbers := by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  simp only
  set w2n : String → Int := fun word =>
    match word with
    | "zero" => 0 | "one" => 1 | "two" => 2 | "three" => 3 | "four" => 4
    | "five" => 5 | "six" => 6 | "seven" => 7 | "eight" => 8 | "nine" => 9
    | _ => -1 with hw2n
  set n2w : Int → String := fun number =>
    match number with
    | 0 => "zero" | 1 => "one" | 2 => "two" | 3 => "three" | 4 => "four"
    | 5 => "five" | 6 => "six" | 7 => "seven" | 8 => "eight" | 9 => "nine"
    | _ => "invalid" with hn2w
  let join : List String → String := fun xs =>
    let head := xs.head!
    let tail := xs.drop 1
    tail.foldl (fun acc word => acc ++ " " ++ word) head
  set ns := numbers.splitOn " " with hns
  set nm := ns.map w2n with hnm
  set sn := nm.mergeSort with hsn
  set sw := sn.map n2w with hsw
  change ¬ -1 ∈ nm at h_pre
  have hjoin_eq : join = myJoin := by
    funext xs
    cases xs with
    | nil => simp [join, myJoin]
    | cons h t => simp [join, myJoin]
  have hw2n_eq : w2n = w2n' := by funext word; simp [hw2n, w2n']
  have hn2w_eq : n2w = n2w' := by funext n; simp [hn2w, n2w']
  have hns_ne : ns ≠ [] := splitOn_ne_nil' numbers
  have hnm_ne : nm ≠ [] := by simp [hnm]; exact hns_ne
  have hsn_ne : sn ≠ [] := by
    have hlen := @List.length_mergeSort Int (fun a b => decide (a ≤ b)) nm
    intro heq
    rw [hsn] at heq
    rw [heq] at hlen
    simp at hlen
    exact hnm_ne (List.length_eq_zero_iff.mp hlen.symm)
  have hsw_ne : sw ≠ [] := by
    intro heq
    simp [hsw] at heq
    exact hsn_ne heq
  have hn_valid : ∀ n ∈ nm, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    intro n hn_in_nm
    have hn_ne : n ≠ -1 := fun heq => h_pre (heq ▸ hn_in_nm)
    simp [hnm] at hn_in_nm
    obtain ⟨word, _, rfl⟩ := hn_in_nm
    rw [hw2n_eq]
    exact w2n_range_ne_neg1 (w2n' word) (by rw [← hw2n_eq]; exact hn_ne) (w2n_range word)
  have hsw_no_space : ∀ s ∈ sw, ' ' ∉ s.data := by
    intro s hs
    simp [hsw] at hs
    obtain ⟨n, hn_mem, rfl⟩ := hs
    have hn_in_nm : n ∈ nm := (List.mergeSort_perm nm _).mem_iff.mp hn_mem
    rw [hn2w_eq]
    exact n2w_no_space_of_valid n (hn_valid n hn_in_nm)
  have hraw_join :
      (sw.drop 1).foldl (fun acc word => acc ++ " " ++ word) sw.head! = myJoin sw := by
    cases sw <;> simp [myJoin]
  rw [hraw_join]
  have hresult_split : (myJoin sw).splitOn " " = sw :=
    splitOn_myJoin' sw hsw_ne hsw_no_space
  have hsw_map : sw.map w2n = sn := by
    simp only [hsw]
    rw [List.map_map]
    have heq : ∀ n ∈ sn, (w2n ∘ n2w) n = n := by
      intro n hn_mem
      simp only [Function.comp]
      have hn_in_nm : n ∈ nm := (List.mergeSort_perm nm _).mem_iff.mp hn_mem
      rw [hw2n_eq, hn2w_eq]
      exact w2n_n2w_of_valid n (hn_valid n hn_in_nm)
    simpa using List.map_eq_map_iff.mpr heq
  rw [hresult_split]
  refine ⟨?_, ?_, ?_⟩
  · simp [hsw, hsn, hnm, List.length_map, List.length_mergeSort]
  · rw [hsw_map]
    exact List.isPerm_iff.mpr (List.mergeSort_perm nm _).symm
  · rw [hsw_map]
    have hpairwise : sn.Pairwise (fun a b => decide (a ≤ b) = true) := by
      rw [hsn]
      apply List.sorted_mergeSort
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at *
        exact le_trans hab hbc
      · intro a b
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        exact (le_total a b).imp id id
    have key : ∀ (l : List Int), l.Pairwise (fun a b => decide (a ≤ b) = true) →
        Spec.postcondition.helper l true = true := by
      intro l
      induction l with
      | nil => simp [Spec.postcondition.helper]
      | cons x xs ih =>
        cases xs with
        | nil => simp [Spec.postcondition.helper]
        | cons y ys =>
          intro hpw
          simp only [List.pairwise_cons] at hpw
          obtain ⟨hxy_all, hpw_rest⟩ := hpw
          have hxy : x ≤ y := by
            have h := hxy_all y List.mem_cons_self
            simpa only [decide_eq_true_eq] using h
          simp only [Spec.postcondition.helper, if_pos hxy]
          apply ih
          simp only [List.pairwise_cons]
          exact hpw_rest
    exact key sn hpairwise

end Proof

end P019
