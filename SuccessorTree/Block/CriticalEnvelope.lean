import Mathlib

/-!
# Least envelopes from critical-level closure

The set-theoretic part of the unmarked envelope criterion. The manuscript
identifies genuine class-map envelopes with closed sets for the operator
of failed full insertion tests. That relational criterion and naturality
of criticality under actual TRAP maps are separate hypotheses here.
-/
namespace SuccessorTree.Block
namespace CriticalEnvelope

universe u v
variable {A : Type u} {B : Type v}

def Closed (root : Set A) (bad : Set A → Set A) (S : Set A) : Prop :=
  root ⊆ S ∧ bad S ⊆ S

/-- Intersection of all closed supersets, written pointwise. -/
def close (root : Set A) (bad : Set A → Set A) (X : Set A) : Set A :=
  {x | ∀ S : Set A, X ⊆ S → Closed root bad S → x ∈ S}

theorem subset_close (root : Set A) (bad : Set A → Set A) (X : Set A) :
    X ⊆ close root bad X := by
  intro x hx S hXS _
  exact hXS hx

theorem close_least {root : Set A} {bad : Set A → Set A} {X S : Set A}
    (hXS : X ⊆ S) (hS : Closed root bad S) :
    close root bad X ⊆ S := by
  intro x hx
  exact hx S hXS hS

theorem close_closed (root : Set A) (bad : Set A → Set A)
    (mono : Monotone bad) (X : Set A) :
    Closed root bad (close root bad X) := by
  constructor
  · intro x hx S _ hS
    exact hS.1 hx
  · intro x hx S hXS hS
    have hsub : close root bad X ⊆ S := close_least hXS hS
    exact hS.2 (mono hsub hx)

theorem close_mono (root : Set A) (bad : Set A → Set A) :
    Monotone (close root bad) := by
  intro X Y hXY x hx S hYS hS
  exact hx S (hXY.trans hYS) hS

theorem close_idem (root : Set A) (bad : Set A → Set A)
    (mono : Monotone bad) (X : Set A) :
    close root bad (close root bad X) = close root bad X := by
  apply Set.Subset.antisymm
  · exact close_least (fun _ hx => hx) (close_closed root bad mono X)
  · exact subset_close root bad (close root bad X)

theorem closed_inter {root : Set A} {bad : Set A → Set A}
    (mono : Monotone bad) {X Y : Set A}
    (hX : Closed root bad X) (hY : Closed root bad Y) :
    Closed root bad (X ∩ Y) := by
  constructor
  · intro x hx
    exact ⟨hX.1 hx, hY.1 hx⟩
  · intro x hx
    exact ⟨hX.2 (mono (show X ∩ Y ⊆ X from fun _ h => h.1) hx),
      hY.2 (mono (show X ∩ Y ⊆ Y from fun _ h => h.2) hx)⟩

/-- Criticality transport implies least-envelope transport.
    There is no choice of gap insertion in this statement. -/
theorem image_close
    (rootA : Set A) (rootB : Set B)
    (badA : Set A → Set A) (badB : Set B → Set B)
    (monoA : Monotone badA) (monoB : Monotone badB)
    (f : A → B) (roots : f '' rootA = rootB)
    (natural : ∀ S : Set A, badB (f '' S) = f '' badA S)
    (X : Set A) :
    f '' close rootA badA X = close rootB badB (f '' X) := by
  let C := close rootA badA X
  let D := close rootB badB (f '' X)
  have hC : Closed rootA badA C := close_closed rootA badA monoA X
  have hD : Closed rootB badB D := close_closed rootB badB monoB (f '' X)
  apply Set.Subset.antisymm
  · have hpre : Closed rootA badA (f ⁻¹' D) := by
      constructor
      · intro x hx
        have hm : f x ∈ f '' rootA := ⟨x, hx, rfl⟩
        rw [roots] at hm
        exact hD.1 hm
      · intro x hx
        have hm : f x ∈ f '' badA (f ⁻¹' D) := ⟨x, hx, rfl⟩
        rw [← natural (f ⁻¹' D)] at hm
        have hsub : f '' (f ⁻¹' D) ⊆ D := by
          rintro y ⟨z, hz, rfl⟩
          exact hz
        exact hD.2 (monoB hsub hm)
    have hxpre : X ⊆ f ⁻¹' D := by
      intro x hx
      exact subset_close rootB badB (f '' X) ⟨x, hx, rfl⟩
    have hCpre : C ⊆ f ⁻¹' D := close_least hxpre hpre
    rintro y ⟨x, hx, rfl⟩
    exact hCpre hx
  · have him : Closed rootB badB (f '' C) := by
      constructor
      · rw [← roots]
        rintro y ⟨x, hx, rfl⟩
        exact ⟨x, hC.1 hx, rfl⟩
      · rw [natural C]
        rintro y ⟨x, hx, rfl⟩
        exact ⟨x, hC.2 hx, rfl⟩
    apply close_least _ him
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, subset_close rootA badA X hx, rfl⟩

end CriticalEnvelope
end SuccessorTree.Block
