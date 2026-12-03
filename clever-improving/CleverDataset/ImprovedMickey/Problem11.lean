import CleverImports

/-
Function: def string_xor(a: str, b: str) -> str

Given two equal-length strings consisting only of 0s and 1s, return a string of
the same length containing their positionwise XOR. Keep every position, including
leading zeroes.
-/

namespace P011

namespace Spec

-- Ground-truth specification

def precondition
    (a b : String) : Prop :=
  -- spec
  a.all (fun c => c = '0' ∨ c = '1') ∧
    b.all (fun c => c = '0' ∨ c = '1') ∧
    a.length = b.length

def postcondition
    (a b : String)
    (h_pre : precondition a b)
    (implementation :
      (a b : String) →
      (h_pre : precondition a b) →
      String)
    (result : String) : Prop :=
  -- spec
  result.length = a.length ∧
    result.all (fun c => c = '0' ∨ c = '1') ∧
    (∀ i, i < a.length →
      let i_pos := String.Pos.mk i;
      (a.get i_pos = b.get i_pos → result.get i_pos = '0') ∧
      (a.get i_pos ≠ b.get i_pos → result.get i_pos = '1'))

def problem_spec
    (implementation : String → String → String)
    (a b : String) : Prop :=
  ∀ h_pre : precondition a b,
    postcondition a b h_pre
      (fun a b _ => implementation a b)
      (implementation a b)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (a b: String) : String :=
  (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data).asString

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: String → String → String)
-- inputs
(a b: String) :=
-- spec
let spec (result: String) :=
  a.all (fun c => c = '0' ∨ c = '1') →
  b.all (fun c => c = '0' ∨ c = '1') →
  a.length = b.length →
  result.length = a.length ∧
  result.all (fun c => c = '0' ∨ c = '1') ∧
  (∀ i, i < a.length →
  let i_pos := String.Pos.mk i;
  (a.get i_pos = b.get i_pos → result.get i_pos = '0') ∧
  (a.get i_pos ≠ b.get i_pos → result.get i_pos = '1'));
-- program termination
∃ result, implementation a b = result ∧
spec result


-- Helper lemmas for the proof
private lemma utf8Len_ascii (l : List Char) (h : ∀ c ∈ l, c.utf8Size = 1) :
    String.utf8Len l = l.length := by
  induction l with
  | nil => simp [String.utf8Len, String.utf8ByteSize.go]
  | cons c cs ih =>
    simp only [String.utf8Len_cons, List.length_cons]
    rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    have hc : c.utf8Size = 1 := h c List.mem_cons_self
    omega

private lemma string_get_ascii (l : List Char) (i : Nat)
    (hi : i < l.length)
    (hascii : ∀ c ∈ l, c.utf8Size = 1) :
    ({ data := l } : String).get ⟨i⟩ = l[i]'hi := by
  have key := @String.get_of_valid (l.take i) (l.drop i)
  rw [List.take_append_drop] at key
  have hlen : (l.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hutf : String.utf8Len (l.take i) = i := by
    rw [utf8Len_ascii _ (fun c hc => hascii c (List.mem_of_mem_take hc))]
    exact hlen
  rw [hutf] at key
  rw [key]
  simp [List.headD]
  rw [List.drop_eq_getElem_cons hi]

private lemma binary_string_get' (s : String) (i : Nat)
    (hi : i < s.data.length)
    (hbin : (s.all fun c => decide (c = '0' ∨ c = '1')) = true) :
    s.get ⟨i⟩ = s.data[i]'hi := by
  apply string_get_ascii
  rw [String.all_iff] at hbin
  intro c hc
  have := hbin c hc
  simp at this
  rcases this with rfl | rfl <;> decide

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(a b: String)
: reference_spec Impl.implementation a b
:= by
  unfold reference_spec Impl.implementation
  simp only []
  refine ⟨_, rfl, ?_⟩
  intro ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · -- Length: zipWith produces list of length min(a.data.length, b.data.length) = a.length
    simp only [String.length]
    change (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data).length = a.data.length
    rw [List.length_zipWith, String.length_data, String.length_data]
    omega
  · -- All chars in result are '0' or '1'
    rw [String.all_iff]
    intro c hc
    change c ∈ (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data) at hc
    rw [List.mem_iff_get] at hc
    obtain ⟨⟨n, hn⟩, rfl⟩ := hc
    rw [List.get_eq_getElem]
    simp [List.getElem_zipWith]
  · -- XOR property: result[i] = '0' iff a[i] = b[i], else '1'
    intro i hi
    have hia : i < a.data.length := by rw [String.length_data]; exact hi
    have hib : i < b.data.length := by rw [String.length_data]; omega
    have ha_get : a.get ⟨i⟩ = a.data[i]'hia := binary_string_get' a i hia ha
    have hb_get : b.get ⟨i⟩ = b.data[i]'hib := binary_string_get' b i hib hb
    have hizw : i < (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data).length := by
      rw [List.length_zipWith, String.length_data, String.length_data]; omega
    have hresult_get :
      (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data).asString.get ⟨i⟩ =
      (List.zipWith (fun ca cb => if ca = cb then '0' else '1') a.data b.data)[i]'hizw := by
      apply string_get_ascii
      intro c hc
      rw [List.mem_iff_get] at hc
      obtain ⟨⟨n, hn⟩, rfl⟩ := hc
      rw [List.get_eq_getElem]
      simp [List.getElem_zipWith]
      split_ifs <;> decide
    constructor
    · intro heq
      rw [hresult_get]
      simp [List.getElem_zipWith]
      rw [ha_get] at heq
      rw [hb_get] at heq
      simp [heq]
    · intro hneq
      rw [hresult_get]
      simp [List.getElem_zipWith]
      rw [ha_get] at hneq
      rw [hb_get] at hneq
      simp [hneq]




-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b: String)
: Spec.problem_spec Impl.implementation a b
:=
by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness a b
  obtain ⟨ha, hb, hab⟩ := h_pre
  simpa only [← heq, Spec.postcondition] using hspec ha hb hab

end Proof

end P011
