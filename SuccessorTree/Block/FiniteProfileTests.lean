import Mathlib

/-!
# Finite separating tests for continuation profiles

The abstract finite-set part of the bounded-envelope profile argument.
The application obtains the finite index set by a bound on envelope
size. We do not formalize the construction of those envelopes here.
-/

namespace SuccessorTree.Block

universe u v

/-- A finite family of sets has a finite collection of witnesses
    testing all inclusions. At most one witness per ordered pair
    of indices is needed. -/
theorem exists_finiteProfileTests {I : Type u} [Fintype I] {D : Type v}
    (P : I → Set D) :
    ∃ W : Finset D, W.card ≤ (Fintype.card I)^2 ∧
      ∀ i j, P i ⊆ P j ↔
        ∀ x ∈ W, x ∈ P i → x ∈ P j := by
  classical
  let bad : Finset (I × I) := Finset.univ.filter
    (fun a => ¬ P a.1 ⊆ P a.2)
  have hbad (a : {x // x ∈ bad}) :
      ∃ x : D, x ∈ P a.val.1 ∧ x ∉ P a.val.2 := by
    have hn : ¬ P a.val.1 ⊆ P a.val.2 :=
      (Finset.mem_filter.mp a.property).2
    by_contra h
    apply hn
    intro x hx
    by_contra hnx
    exact h ⟨x, hx, hnx⟩
  let pick : {x // x ∈ bad} → D :=
    fun a => Classical.choose (hbad a)
  let W := bad.attach.image pick
  refine ⟨W, ?_, ?_⟩
  · calc
      W.card ≤ bad.attach.card := Finset.card_image_le
      _ = bad.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (I × I)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = (Fintype.card I)^2 := by simp [pow_two]
  · intro i j
    constructor
    · intro hij x _ hx
      exact hij hx
    · intro h
      by_contra hn
      have hab : (i,j) ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      let a : {x // x ∈ bad} := ⟨(i,j), hab⟩
      have hmem : pick a ∈ W :=
        Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
      have hspec : pick a ∈ P i ∧ pick a ∉ P j :=
        Classical.choose_spec (hbad a)
      exact hspec.2 (h (pick a) hmem hspec.1)

/-- A decreasing profile trace can meet an antichain in at most one
    of its indexed profiles. This is the unambiguity check for the
    ordinary persistent colouring by incomparable ages. -/
theorem chain_profile_hit_unique {I : Type u} {D : Type v}
    (P : I → Set D) (trace : ℕ → Set D)
    (anti : Antitone trace)
    (incomparable : ∀ i j, i ≠ j → ¬ P i ⊆ P j)
    {i j : I} {m n : ℕ}
    (hi : trace m = P i) (hj : trace n = P j) : i = j := by
  by_contra hne
  rcases le_total m n with h | h
  · have hs : trace n ⊆ trace m := anti h
    rw [hj, hi] at hs
    exact incomparable j i (Ne.symm hne) hs
  · have hs : trace m ⊆ trace n := anti h
    rw [hi, hj] at hs
    exact incomparable i j hne hs

/-- Equality of finite tests detects equality when the profiles belong
    to the chosen finite family. -/
theorem profile_eq_of_tests {I : Type u} {D : Type v}
    (P : I → Set D) (W : Finset D)
    (tests : ∀ i j, P i ⊆ P j ↔
      ∀ x ∈ W, x ∈ P i → x ∈ P j)
    (i j : I)
    (same : ∀ x ∈ W, x ∈ P i ↔ x ∈ P j) :
    P i = P j := by
  apply Set.Subset.antisymm
  · exact (tests i j).mpr (fun x hx h => (same x hx).mp h)
  · exact (tests j i).mpr (fun x hx h => (same x hx).mpr h)

end SuccessorTree.Block
