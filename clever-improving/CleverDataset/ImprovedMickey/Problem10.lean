import CleverImports
import Mathlib.Data.List.Palindrome

/-
Function: def make_palindrome(string: str) -> str

Find the shortest palindrome that begins with the supplied string. One way
is to find the longest palindromic suffix of the input, then append the reverse
of the prefix before that suffix.

Public examples
make_palindrome("") → ""
make_palindrome("cat") → "catac"
make_palindrome("cata") → "catac"
-/

namespace P010

namespace Spec

def precondition (string : String) : Prop := True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      String)
    (result : String) : Prop :=
  is_palindrome result ∧
  result.length ≥ string.length ∧
  string.isPrefixOf result ∧
  ∀ possible_palindrome : String,
    string.isPrefixOf possible_palindrome →
    is_palindrome possible_palindrome →
    result.length ≤ possible_palindrome.length

def problem_spec
    (implementation : String → String)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Stop at the first palindromic suffix, then mirror the skipped prefix.
def complete : List Char → List Char
  | [] => []
  | x :: xs =>
      if List.Palindrome (x :: xs) then x :: xs
      else x :: (complete xs ++ [x])

def implementation (string : String) : String :=
  (complete string.toList).asString

end Impl

namespace Proof

private theorem complete_spec (cs : List Char) :
    List.Palindrome (Impl.complete cs) ∧ cs <+: Impl.complete cs ∧
    ∀ other, List.Palindrome other → cs <+: other →
      (Impl.complete cs).length ≤ other.length := by
  induction cs with
  | nil => simp [Impl.complete, List.Palindrome.nil]
  | cons x xs ih =>
    by_cases h : List.Palindrome (x :: xs)
    · simp only [Impl.complete, if_pos h]
      exact ⟨h, List.prefix_refl _, fun other _ hp => hp.length_le⟩
    · simp only [Impl.complete, if_neg h]
      refine ⟨List.Palindrome.cons_concat x ih.1,
        List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append_of_prefix ih.2.1⟩, ?_⟩
      intro other hpal hprefix
      have hlt : (x :: xs).length < other.length := by
        have hle := hprefix.length_le
        by_contra hn
        have heq : x :: xs = other := hprefix.eq_of_length (by omega)
        exact h (heq ▸ hpal)
      cases hpal with
      | nil => simp at hprefix
      | singleton c =>
          simp at hlt
      | @cons_concat c middle hmiddle =>
          obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hprefix
          have hlen : xs.length ≤ middle.length := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hlt
            omega
          have hmid : xs <+: middle :=
            List.prefix_of_prefix_length_le htail (List.prefix_append middle [x]) hlen
          have := ih.2.2 middle hmiddle hmid
          simp only [List.length_cons, List.length_append, List.length_nil]
          omega

-- Relate the byte-oriented String prefix test to character-list prefixes.
open private String.substrEq.loop from Init.Data.String.Basic

private theorem prefix_loop (xs ys left right : List Char)
    (hlen : String.utf8Len xs ≤ String.utf8Len ys) :
    String.substrEq.loop ⟨left ++ xs⟩ ⟨right ++ ys⟩
      ⟨String.utf8Len left⟩ ⟨String.utf8Len right⟩
      ⟨String.utf8Len left + String.utf8Len xs⟩ = true ↔ xs <+: ys := by
  induction xs generalizing ys left right with
  | nil => simp [String.substrEq.loop]
  | cons x xs ih =>
    cases ys with
    | nil =>
        have := x.utf8Size_pos
        simp only [String.utf8Len_cons, String.utf8Len_nil] at hlen
        omega
    | cons y ys =>
        rw [String.substrEq.loop]
        have hpos : String.utf8Len left <
            String.utf8Len left + String.utf8Len (x :: xs) := by
          simp only [String.utf8Len_cons]
          have := x.utf8Size_pos
          omega
        simp only [hpos, dif_pos, String.get_of_valid, List.headD_cons,
          Bool.and_eq_true, beq_iff_eq]
        by_cases hxy : x = y
        · subst y
          have hlen' : String.utf8Len xs ≤ String.utf8Len ys := by
            simpa only [String.utf8Len_cons, Nat.add_le_add_iff_right] using hlen
          have step := ih ys (left ++ [x]) (right ++ [x]) hlen'
          simpa [List.cons_prefix_cons, List.append_assoc, String.utf8Len_cons,
            String.Pos.addChar_eq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step
        · simp [hxy, List.cons_prefix_cons]

private theorem string_prefix_iff (s t : String) :
    s.isPrefixOf t = true ↔ s.toList <+: t.toList := by
  cases s with
  | mk xs =>
    cases t with
    | mk ys =>
      simp only [String.isPrefixOf, String.substrEq, String.endPos_eq,
        String.Pos.byteIdx_zero, Nat.zero_add, le_refl, decide_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hlen, hloop⟩
        apply (prefix_loop xs ys [] [] hlen).mp
        simpa only [List.nil_append, String.utf8Len_nil, Nat.zero_add] using hloop
      · intro hp
        have hlen := String.utf8Len_le_of_prefix hp
        refine ⟨hlen, ?_⟩
        simpa only [List.nil_append, String.utf8Len_nil, Nat.zero_add] using
          (prefix_loop xs ys [] [] hlen).mpr hp

theorem isPrefixOf_toList_prefix (p s : String)
    (h : p.isPrefixOf s = true) : p.toList <+: s.toList := by
  exact (string_prefix_iff p s).mp h

theorem isPrefixOf_length_le (p s : String)
    (h : p.isPrefixOf s = true) : p.length ≤ s.length := by
  exact (isPrefixOf_toList_prefix p s h).length_le

#print axioms isPrefixOf_toList_prefix
#print axioms isPrefixOf_length_le

theorem correctness (string : String) :
    Spec.problem_spec Impl.implementation string := by
  intro h_pre
  obtain ⟨hpal, hprefix, hmin⟩ := complete_spec string.toList
  change is_palindrome (Impl.implementation string) ∧ _
  refine ⟨?_, hprefix.length_le, ?_, ?_⟩
  · simp only [is_palindrome, decide_eq_true_eq]
    apply String.ext
    exact hpal.reverse_eq.symm
  · exact (string_prefix_iff _ _).mpr hprefix
  · intro other hp hpalindrome
    apply hmin other.toList
    · apply List.Palindrome.of_reverse_eq
      have heq : other = other.toList.reverse.asString := by
        simpa only [is_palindrome, decide_eq_true_eq] using hpalindrome
      exact (congrArg String.toList heq).symm
    · exact (string_prefix_iff _ _).mp hp

end Proof

end P010
