import Mathlib.Tactic

/-!
# Density of a colour above a refinement

The relative next-vertex argument uses this elementary lemma instead
of Hales--Jewett. No tree, fusion or Ramsey-space axiom is needed.
Only the selectable descendants are coloured in the application.
The extension and factorisation of actual class maps are separate
mathematical hypotheses.
-/

namespace SuccessorTree.Block

universe u v
variable {P : Type u} [Preorder P] {C : Type v} [Fintype C]

/-- Every further extension admits a selectable descendant of colour c. -/
def ColourDenseAbove (selectable : P → Prop) (colour : P → C)
    (c : C) (p : P) : Prop :=
  ∀ q, p ≤ q → ∃ s, q ≤ s ∧ selectable s ∧ colour s = c

theorem exists_colourDenseAbove
    (selectable : P → Prop) (colour : P → C)
    (descendant : ∀ p, ∃ q, p ≤ q ∧ selectable q)
    (p : P) :
    ∃ q, p ≤ q ∧ ∃ c, ColourDenseAbove selectable colour c q := by
  classical
  by_contra h
  have avoid (s : P) (hs : p ≤ s) (c : C) :
      ∃ t, s ≤ t ∧ ∀ z, t ≤ z → selectable z → colour z ≠ c := by
    by_contra ha
    apply h
    refine ⟨s, hs, c, ?_⟩
    intro t ht
    by_contra hb
    apply ha
    refine ⟨t, ht, ?_⟩
    intro z hz hsel heq
    exact hb ⟨z, hz, hsel, heq⟩
  have avoidAll (S : Finset C) :
      ∃ q, p ≤ q ∧ ∀ z, q ≤ z → selectable z → colour z ∉ S := by
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨p, le_rfl, by simp⟩
    | @insert c S hc ih =>
        obtain ⟨q, hpq, hq⟩ := ih
        obtain ⟨t, hqt, ht⟩ := avoid q hpq c
        refine ⟨t, le_trans hpq hqt, ?_⟩
        intro z htz hsel hmem
        rcases Finset.mem_insert.mp hmem with hEq | hS
        · exact ht z htz hsel hEq
        · exact hq z (le_trans hqt htz) hsel hS
  obtain ⟨q, _, hq⟩ := avoidAll Finset.univ
  obtain ⟨z, hqz, hsel⟩ := descendant q
  exact hq z hqz hsel (Finset.mem_univ _)

end SuccessorTree.Block
