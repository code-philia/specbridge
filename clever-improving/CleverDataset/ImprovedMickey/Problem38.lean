import CleverImports

/-
Function: def encode_cyclic(s: str) -> str

Starting at the beginning of the string, split it into nonoverlapping groups of
three characters. Rotate each complete group one place to the left, turning
"abc" into "bca". Leave a final group of one or two characters unchanged.

Public examples
encode_cyclic("abcdef") → "bcaefd"
encode_cyclic("abcde") → "bcade"
encode_cyclic("ab") → "ab"
-/

namespace P038

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  -- no input restriction
  True

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      String)
    (result : String) : Prop :=
  let n := s.length
  let extract (chars : List Char) (start_index : ℕ) (end_index : ℕ) :=
    (chars.drop start_index).take (end_index - start_index + 1)

  -- encoded string should rotate every group of three characters
    let encoded_chars := result.toList
    let original_chars := s.toList
    -- encoded string keeps the same length
    encoded_chars.length = n ∧
    -- every complete group of three characters is cyclically shifted
    (∀ i : ℕ,
      i * 3 + 3 ≤ n →
      extract encoded_chars (i * 3) (i * 3 + 2) =
        [original_chars.get! (i * 3 + 1),
         original_chars.get! (i * 3 + 2),
         original_chars.get! (i * 3)]) ∧
    -- remaining characters at the end stay unchanged
    (n % 3 ≠ 0 →
      extract encoded_chars (n - n % 3) (n - 1) =
      extract original_chars (n - n % 3) (n - 1))

def problem_spec
    (implementation : String → String)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s: String) : String :=
  let rec encodeList : List Char → List Char
    | a :: b :: c :: rest => b :: c :: a :: encodeList rest
    | rest => rest
  (encodeList s.toList).asString

end Impl

namespace Proof

private def encodeListAux : List Char → List Char
  | a :: b :: c :: rest => b :: c :: a :: encodeListAux rest
  | rest => rest

private lemma encodeListAux_length : ∀ l : List Char, (encodeListAux l).length = l.length := by
  intro l
  induction l using encodeListAux.induct with
  | case1 a b c rest ih =>
      simp [encodeListAux, List.length_cons, ih]
  | case2 l _ =>
      simp [encodeListAux]

private lemma impl_encodeList_eq : ∀ l : List Char,
    Impl.implementation.encodeList l = encodeListAux l := by
  intro l
  induction l using encodeListAux.induct with
  | case1 a b c rest ih =>
      simp only [Impl.implementation.encodeList, encodeListAux]
      exact congrArg (b :: c :: a :: ·) ih
  | case2 rest hne =>
      simp only [encodeListAux]
      match rest with
      | [] => simp [Impl.implementation.encodeList]
      | [x] => simp [Impl.implementation.encodeList]
      | [x, y] => simp [Impl.implementation.encodeList]
      | x :: y :: z :: w => exfalso; exact hne x y z w rfl

private lemma implementation_eq (s : String) :
    Impl.implementation s = (encodeListAux s.toList).asString := by
  simp only [Impl.implementation]
  congr 1
  exact impl_encodeList_eq s.toList

private lemma encodeListAux_drop_mul3 : ∀ (l : List Char) (k : Nat),
    (encodeListAux l).drop (k * 3) = encodeListAux (l.drop (k * 3)) := by
  intro l k
  induction k generalizing l with
  | zero => simp
  | succ n ih =>
      induction l using encodeListAux.induct with
      | case1 a b c rest =>
          simp only [encodeListAux]
          rw [show (n + 1) * 3 = n * 3 + 3 by ring]
          simp only [List.drop_succ_cons]
          rw [ih rest]
      | case2 rest hne =>
          have henc : encodeListAux rest = rest := by
            match rest with
            | [] => simp [encodeListAux]
            | [x] => simp [encodeListAux]
            | [x, y] => simp [encodeListAux]
            | x :: y :: z :: w => exfalso; exact hne x y z w rfl
          rw [henc]
          have hlen : rest.length < 3 := by
            match rest with
            | [] => simp
            | [x] => simp
            | [x, y] => simp
            | x :: y :: z :: w => exfalso; exact hne x y z w rfl
          have hdrop : rest.drop ((n + 1) * 3) = [] := by
            apply List.drop_eq_nil_of_le
            omega
          rw [hdrop]
          simp [encodeListAux]

private lemma encodeListAux_group : ∀ (l : List Char) (i : Nat),
    i * 3 + 3 ≤ l.length →
    ((encodeListAux l).drop (i * 3)).take 3 =
      [l[i * 3 + 1]!, l[i * 3 + 2]!, l[i * 3]!] := by
  intro l i h
  rw [encodeListAux_drop_mul3]
  have hlen : 3 ≤ (l.drop (i * 3)).length := by
    rw [List.length_drop]
    omega
  obtain ⟨a, b, c, rest, heq⟩ : ∃ a b c rest, l.drop (i * 3) = a :: b :: c :: rest := by
    match hl : l.drop (i * 3) with
    | [] => simp [hl] at hlen
    | [x] => simp [hl] at hlen
    | [x, y] => simp [hl] at hlen
    | x :: y :: z :: rest => exact ⟨x, y, z, rest, rfl⟩
  rw [heq, encodeListAux]
  simp only [List.take_succ_cons, List.take_zero]
  have getElem_drop : ∀ j, i * 3 + j < l.length → l[i * 3 + j]! = (l.drop (i * 3))[j]! := by
    intro j hj
    have h2 : j < (l.drop (i * 3)).length := by
      simp
      omega
    rw [getElem!_pos l (i * 3 + j) hj, getElem!_pos (l.drop (i * 3)) j h2]
    simp [List.getElem_drop]
  have ha : l[i * 3]! = a := by
    rw [show i * 3 = i * 3 + 0 from (Nat.add_zero _).symm]
    rw [getElem_drop 0 (by omega)]
    simp [heq]
  have hb : l[i * 3 + 1]! = b := by
    rw [getElem_drop 1 (by omega)]
    simp [heq]
  have hc : l[i * 3 + 2]! = c := by
    rw [getElem_drop 2 (by omega)]
    simp [heq]
  rw [ha, hb, hc]

private lemma encodeListAux_remainder : ∀ l : List Char,
    l.length % 3 ≠ 0 →
    (encodeListAux l).drop (l.length - l.length % 3) =
      l.drop (l.length - l.length % 3) := by
  intro l h
  set k := l.length / 3
  have hk : l.length - l.length % 3 = k * 3 := by
    have := Nat.div_add_mod l.length 3
    omega
  rw [hk, encodeListAux_drop_mul3]
  have hrem : (l.drop (k * 3)).length = l.length % 3 := by
    rw [List.length_drop]
    omega
  have hlt3 : (l.drop (k * 3)).length < 3 := by
    rw [hrem]
    omega
  match hl : l.drop (k * 3) with
  | [] => simp [encodeListAux]
  | [x] => simp [encodeListAux]
  | [x, y] => simp [encodeListAux]
  | x :: y :: z :: rest =>
      exfalso
      simp [hl] at hlt3
      omega

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s :=
by
  intro h_pre
  rw [implementation_eq]
  refine ⟨?_, ?_, ?_⟩
  · show (encodeListAux s.toList).asString.toList.length = s.length
    show (encodeListAux s.toList).length = s.toList.length
    exact encodeListAux_length s.toList
  · intro i hi
    change ((encodeListAux s.toList).drop (i * 3)).take (i * 3 + 2 - i * 3 + 1) =
      [s.toList.get! (i * 3 + 1), s.toList.get! (i * 3 + 2), s.toList.get! (i * 3)]
    have h3 : i * 3 + 2 - i * 3 + 1 = 3 := by omega
    rw [h3]
    simp only [List.get!_eq_getElem!]
    exact encodeListAux_group s.toList i hi
  · intro hmod
    change ((encodeListAux s.toList).drop (s.length - s.length % 3)).take
        (s.length - 1 - (s.length - s.length % 3) + 1) =
      (s.toList.drop (s.length - s.length % 3)).take
        (s.length - 1 - (s.length - s.length % 3) + 1)
    have hsimp : s.length - 1 - (s.length - s.length % 3) + 1 = s.length % 3 := by
      omega
    rw [hsimp]
    congr 1
    have hlen : s.length = s.toList.length := rfl
    rw [hlen]
    exact encodeListAux_remainder s.toList hmod

end Proof

end P038
