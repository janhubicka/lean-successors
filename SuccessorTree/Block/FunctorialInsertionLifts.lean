import Mathlib.Tactic

/-!
# Functorial lifts from order adjoints

This is the abstract order-theoretic part of the full-type insertion
construction. Restriction of insertion actions is contravariant.
Surjective restrictions with adjoints admit sections, and the adjoints
compose strictly. No concrete age, annotated history monoid or
Ramsey/coverage theorem is formalised in this module.
-/

namespace SuccessorTree.Block

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

/-- A left adjoint of a surjective restriction is a section. -/
theorem leftLift_section (r : Y → X) (l : X → Y)
    (adj : ∀ x y, l x ≤ y ↔ x ≤ r y)
    (surj : Function.Surjective r) : Function.RightInverse l r := by
  have hr : Monotone r := by
    intro a b hab
    exact (adj (r a) b).mp
      (le_trans ((adj (r a) a).mpr le_rfl) hab)
  intro x
  obtain ⟨y, hy⟩ := surj x
  have hly : l x ≤ y := (adj x y).mpr (by rw [hy])
  apply le_antisymm
  · calc
      r (l x) ≤ r y := hr hly
      _ = x := hy
  · exact (adj x (l x)).mp le_rfl

/-- Dually, a right adjoint of a surjective restriction is a section. -/
theorem rightLift_section (r : Y → X) (l : X → Y)
    (adj : ∀ y x, r y ≤ x ↔ y ≤ l x)
    (surj : Function.Surjective r) : Function.RightInverse l r := by
  have hr : Monotone r := by
    intro a b hab
    exact (adj a (r b)).mpr
      (le_trans hab ((adj b (r b)).mp le_rfl))
  intro x
  obtain ⟨y, hy⟩ := surj x
  have hyl : y ≤ l x := (adj y x).mp (by rw [hy])
  apply le_antisymm
  · exact (adj (l x) x).mpr le_rfl
  · calc
      x = r y := hy.symm
      _ ≤ r (l x) := hr hyl

/-- The chosen left lifts compose when the restrictions compose. -/
theorem leftLift_comp (r : Y → X) (s : Z → Y)
    (l : X → Y) (m : Y → Z) (n : X → Z)
    (hl : ∀ x y, l x ≤ y ↔ x ≤ r y)
    (hm : ∀ y z, m y ≤ z ↔ y ≤ s z)
    (hn : ∀ x z, n x ≤ z ↔ x ≤ r (s z)) :
    n = m ∘ l := by
  have hc (x : X) (z : Z) :
      m (l x) ≤ z ↔ x ≤ r (s z) :=
    (hm (l x) z).trans (hl x (s z))
  funext x
  change n x = m (l x)
  apply le_antisymm
  · exact (hn x (m (l x))).mpr ((hc x (m (l x))).mp le_rfl)
  · exact (hc x (n x)).mpr ((hn x (n x)).mp le_rfl)

/-- The dual composition rule for greatest admissible lifts. -/
theorem rightLift_comp (r : Y → X) (s : Z → Y)
    (l : X → Y) (m : Y → Z) (n : X → Z)
    (hl : ∀ y x, r y ≤ x ↔ y ≤ l x)
    (hm : ∀ z y, s z ≤ y ↔ z ≤ m y)
    (hn : ∀ z x, r (s z) ≤ x ↔ z ≤ n x) :
    n = m ∘ l := by
  have hc (z : Z) (x : X) :
      r (s z) ≤ x ↔ z ≤ m (l x) :=
    (hl (s z) x).trans (hm z (l x))
  funext x
  change n x = m (l x)
  apply le_antisymm
  · exact (hc (n x) x).mp ((hn (n x) x).mpr le_rfl)
  · exact (hn (m (l x)) x).mp ((hc (m (l x)) x).mpr le_rfl)

theorem leftLift_id (l : X → X)
    (adj : ∀ x y, l x ≤ y ↔ x ≤ y) : l = id := by
  funext x
  exact le_antisymm ((adj x x).mpr le_rfl) ((adj x (l x)).mp le_rfl)

theorem rightLift_id (l : X → X)
    (adj : ∀ y x, y ≤ x ↔ y ≤ l x) : l = id := by
  funext x
  exact le_antisymm ((adj (l x) x).mpr le_rfl) ((adj x x).mp le_rfl)

end SuccessorTree.Block
