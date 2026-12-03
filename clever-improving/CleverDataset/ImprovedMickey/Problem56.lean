import CleverImports

/-
Function: def correct_bracketing(brackets: str) -> Bool

The input consists only of "<" and ">". Return True exactly when these brackets
are properly balanced. No prefix may contain more closing than opening brackets,
and the totals must be equal.

Public examples
correct_bracketing("<") → False
correct_bracketing("<>") → True
correct_bracketing("<<><>>") → True
correct_bracketing("><<>") → False
-/

namespace P056

namespace Spec

-- Ground-truth specification

def precondition
    (brackets : String) : Prop :=
  -- spec
  brackets.data.all (fun c => c = '<' ∨ c = '>')

def postcondition
    (brackets : String)
    (h_pre : precondition brackets)
    (implementation :
      (brackets : String) →
      (h_pre : precondition brackets) →
      Bool)
    (result : Bool) : Prop :=
  -- spec
  result ↔ balanced_paren_non_computable brackets '<' '>'

def problem_spec
    (implementation : String → Bool)
    (brackets : String) : Prop :=
  ∀ h_pre : precondition brackets,
    postcondition brackets h_pre
      (fun brackets _ => implementation brackets)
      (implementation brackets)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (brackets: String) : Bool :=
  let rec go : List Char → Nat → Bool
    | [], depth => depth == 0
    | c :: rest, depth =>
        if c = '<' then
          go rest (depth + 1)
        else if c = '>' then
          match depth with
          | 0 => false
          | depth' + 1 => go rest depth'
        else
          go rest depth
  go brackets.data 0

end Impl

namespace Proof

private lemma go_iff (cs : List Char) (d : Nat)
    (hall : ∀ c ∈ cs, c = '<' ∨ c = '>') :
    Impl.implementation.go cs d = true ↔
    (∀ i, i ≤ cs.length →
      (cs.take i).count '>' ≤ (cs.take i).count '<' + d) ∧
    (cs.count '<' + d = cs.count '>') := by
  induction cs generalizing d with
  | nil =>
      simp [Impl.implementation.go]
  | cons c rest ih =>
      have hc : c = '<' ∨ c = '>' := hall c List.mem_cons_self
      have hrest : ∀ x ∈ rest, x = '<' ∨ x = '>' :=
        fun x hx => hall x (List.mem_cons_of_mem c hx)
      rcases hc with rfl | rfl
      · have hgo : Impl.implementation.go ('<' :: rest) d =
            Impl.implementation.go rest (d + 1) := by
          simp [Impl.implementation.go]
        rw [hgo, ih (d + 1) hrest]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simp
            | succ i =>
                have := h1 i (by simp [List.length_cons] at hi; omega)
                simp [List.take_succ_cons]
                omega
          · simp
            omega
        · intro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · intro i hi
            have := h1 (i + 1) (by simp [List.length_cons]; omega)
            simp [List.take_succ_cons] at this
            omega
          · simp at h2
            omega
      · cases d with
        | zero =>
            have hgo : Impl.implementation.go ('>' :: rest) 0 = false := by
              simp [Impl.implementation.go]
            simp only [hgo, Bool.false_eq_true, false_iff]
            intro ⟨h1, _⟩
            have := h1 1 (by simp [List.length_cons])
            simp [List.take_succ_cons] at this
        | succ d' =>
            have hgo : Impl.implementation.go ('>' :: rest) (d' + 1) =
                Impl.implementation.go rest d' := by
              simp [Impl.implementation.go]
            rw [hgo, ih d' hrest]
            constructor
            · intro ⟨h1, h2⟩
              refine ⟨?_, ?_⟩
              · intro i hi
                cases i with
                | zero => simp
                | succ i =>
                    have := h1 i (by simp [List.length_cons] at hi; omega)
                    simp [List.take_succ_cons]
                    omega
              · simp
                omega
            · intro ⟨h1, h2⟩
              refine ⟨?_, ?_⟩
              · intro i hi
                have := h1 (i + 1) (by simp [List.length_cons]; omega)
                simp [List.take_succ_cons] at this
                omega
              · simp at h2
                omega

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(brackets: String)
: Spec.problem_spec Impl.implementation brackets :=
by
  intro h_pre
  have hall' : ∀ c ∈ brackets.data, c = '<' ∨ c = '>' := by
    intro c hc
    have := List.all_eq_true.mp h_pre c hc
    simp at this
    exact this
  unfold Spec.postcondition Impl.implementation
  rw [go_iff brackets.data 0 hall']
  unfold balanced_paren_non_computable
  simp only [String.toList, add_zero]

end Proof

end P056
