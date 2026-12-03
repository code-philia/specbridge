import CleverImports

/-
Function: def exchange(lst1: list[int], lst2: list[int]) -> str

In this problem, you will implement a function that takes two lists of numbers,
and determines whether it is possible to perform an exchange of elements
between them to make lst1 a list of only even numbers.
There is no limit on the number of exchanged elements between lst1 and lst2.
If it is possible to exchange elements between the lst1 and lst2 to make
all the elements of lst1 to be even, return "YES".
Otherwise, return "NO". It is assumed that the input lists will be non-empty.
-/

namespace P110

namespace Spec

def exchangeValid (lst1 lst2 : List Int) (exchange : List (Nat × Nat)) : Prop :=
  let lst1_idxs := exchange.map Prod.fst
  let lst2_idxs := exchange.map Prod.snd
  lst1_idxs.all (fun i => i < lst1.length) ∧
  lst2_idxs.all (fun i => i < lst2.length) ∧
  lst1_idxs.Nodup ∧ lst2_idxs.Nodup ∧
  ∀ i : Fin lst1.length,
    ((i : Nat) ∉ lst1_idxs → Even (lst1.get! i)) ∧
    ((i : Nat) ∈ lst1_idxs →
      let i_idx := (lst1_idxs.indexesOf (i : Nat)).head!
      Even (lst2.get! (lst2_idxs.get! i_idx)))

instance (lst1 lst2 : List Int) (e : List (Nat × Nat)) :
    Decidable (exchangeValid lst1 lst2 e) := by
  unfold exchangeValid
  infer_instance


-- Ground-truth specification

def precondition
    (lst1 : List Int)
    (lst2 : List Int) : Prop :=
  lst1 ≠ [] ∧ lst2 ≠ []

def postcondition
    (lst1 : List Int)
    (lst2 : List Int)
    (h_pre : precondition lst1 lst2)
    (implementation :
      (lst1 : List Int) →
      (lst2 : List Int) →
      (h_pre : precondition lst1 lst2) →
      String)
    (result : String) : Prop :=
  let exchangePossible := ∃ exchange, exchangeValid lst1 lst2 exchange
  (result = "YES" ↔ exchangePossible) ∧
  (result = "NO" ↔ ¬ exchangePossible)

def problem_spec
    (implementation : List Int → List Int → String)
    (lst1 : List Int)
    (lst2 : List Int) : Prop :=
  ∀ h_pre : precondition lst1 lst2,
    postcondition lst1 lst2 h_pre
      (fun lst1 lst2 _ => implementation lst1 lst2)
      (implementation lst1 lst2)

end Spec

namespace Impl

-- Ground-truth implementation
def candidates (lst1 lst2 : List Int) : List (List (Nat × Nat)) :=
  (((List.range lst1.length).product (List.range lst2.length)).sublists).flatMap
    List.permutations

def implementation (lst1 lst2 : List Int) : String :=
  if (candidates lst1 lst2).any (fun e => decide (Spec.exchangeValid lst1 lst2 e)) then
    "YES"
  else "NO"

lemma valid_mem_candidates (lst1 lst2 : List Int) (e : List (Nat × Nat))
    (he : Spec.exchangeValid lst1 lst2 e) : e ∈ candidates lst1 lst2 := by
  rcases he with ⟨h1,h2,hn1,_,_⟩
  have hn : e.Nodup := List.Nodup.of_map Prod.fst hn1
  have hsub : e ⊆ (List.range lst1.length).product (List.range lst2.length) := by
    intro p hp
    have hi := (List.all_eq_true.mp h1) p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hj := (List.all_eq_true.mp h2) p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact List.mem_product.mpr ⟨List.mem_range.mpr (of_decide_eq_true hi),
      List.mem_range.mpr (of_decide_eq_true hj)⟩
  obtain ⟨s, hperm, hs⟩ := List.subperm_of_subset hn hsub
  unfold candidates
  apply List.mem_flatMap.mpr
  exact ⟨s, List.mem_sublists.mpr hs, List.mem_permutations.mpr hperm.symm⟩

lemma any_iff (lst1 lst2 : List Int) :
    (candidates lst1 lst2).any (fun e => decide (Spec.exchangeValid lst1 lst2 e)) ↔
    ∃ e, Spec.exchangeValid lst1 lst2 e := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e,_,he⟩; exact ⟨e,he⟩
  · rintro ⟨e,he⟩; exact ⟨e, valid_mem_candidates lst1 lst2 e he, he⟩

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst1: List Int)
(lst2: List Int)
: Spec.problem_spec Impl.implementation lst1 lst2
:= by
  intro _
  unfold Spec.postcondition implementation
  rw [← any_iff]
  split_ifs with h <;> simp [h]

end Proof

end P110
