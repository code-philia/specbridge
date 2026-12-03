import CleverImports

/-
Function: def is_happy(s: str) -> bool

A string is happy if it has at least three characters and each consecutive
window of three characters contains three pairwise distinct characters. Return
True exactly when the string is happy.

Public examples
is_happy("a") → False
is_happy("aa") → False
is_happy("abcd") → True
is_happy("aabb") → False
is_happy("adb") → True
-/

namespace P080

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  True

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      Bool)
    (result : Bool) : Prop :=
  result ↔
      (3 ≤ s.length) ∧
      ¬ (∃ i j, i < j ∧ j < s.length ∧ j - i ≤ 2 ∧
        s.data.get! i = s.data.get! j)

def problem_spec
    (implementation : String → Bool)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s: String) : Bool :=
  decide (3 ≤ s.length) &&
  (List.range s.length).all (fun i =>
    (List.range s.length).all (fun j =>
      !(decide (i < j ∧ j < s.length ∧ j - i ≤ 2 ∧ s.data.get! i = s.data.get! j))))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  simp only [Bool.and_eq_true, decide_eq_true_eq,
             List.all_eq_true, List.mem_range]
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · exact h1
    · intro ⟨i, j, hij, hj, hjmi, heq⟩
      have hi : i < s.length := by omega
      have hbad := h2 i hi j hj
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hbad
      exact hbad ⟨hij, hj, hjmi, heq⟩
  · intro ⟨h1, h2⟩
    constructor
    · exact h1
    · intro i hi j hj
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro ⟨hij, hj', hjmi, heq⟩
      exact h2 ⟨i, j, hij, hj', hjmi, heq⟩

end Proof

end P080
