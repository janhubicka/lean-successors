import SuccessorTree.Block.RelativeColourDensity

/-!
# Endpoint reduction and simultaneous cofinal density

The abstract lemmas used by the unmarked endpoint-row representation.
The endpoint criterion takes the class-map factorization as a separate
hypothesis. It does not itself formalize relational TRAP, Halpern--Lauchli,
the Ellentuck axioms, or the realization/envelope transfer.
-/

namespace SuccessorTree.Block

universe u v w x y

section Endpoints

variable {A : Type u} {B : Type v} {D : Type w} {Z : Type x}

def endpointFrontier (w : A → B) (parent : Z → B)
    (allowed : A → Z → Prop) : Set Z :=
  {z | ∃ a, parent z = w a ∧ allowed a z}

def endpointBlockFrontier (u : D → B) (parent : Z → B)
    (reachable : Set D) (allowed : D → Z → Prop) : Set Z :=
  {z | ∃ c, c ∈ reachable ∧ parent z = u c ∧ allowed c z}

/-- Prefix recovery and transport of allowed children give an exact
    characterization of a full frontier inclusion by endpoints. -/
theorem endpointFrontier_subset_iff
    (w : A → B) (u : D → B) (parent : Z → B)
    (rootB : B → A) (rootD : D → A) (reachable : Set D)
    (allowA : A → Z → Prop) (allowD : D → Z → Prop)
    (hw : ∀ a, rootB (w a) = a)
    (hu : ∀ c, rootB (u c) = rootD c)
    (nonempty : ∀ a, ∃ z, parent z = w a ∧ allowA a z)
    (transfer : ∀ a c z, rootD c = a → w a = u c →
        parent z = w a → allowA a z → allowD c z) :
    endpointFrontier w parent allowA ⊆
      endpointBlockFrontier u parent reachable allowD ↔
      ∀ a, ∃ c, c ∈ reachable ∧ rootD c = a ∧ w a = u c := by
  constructor
  · intro h a
    obtain ⟨z, hz, ha⟩ := nonempty a
    have hmem : z ∈ endpointFrontier w parent allowA :=
      ⟨a, hz, ha⟩
    have hmem' := h hmem
    obtain ⟨c, hc, hzc, _⟩ := hmem'
    have heq : w a = u c := hz.symm.trans hzc
    refine ⟨c, hc, ?_, heq⟩
    calc
      rootD c = rootB (u c) := (hu c).symm
      _ = rootB (w a) := congrArg rootB heq.symm
      _ = a := hw a
  · intro h z hz
    obtain ⟨a, hza, ha⟩ := hz
    obtain ⟨c, hc, hroot, heq⟩ := h a
    exact ⟨c, hc, hza.trans heq, transfer a c z hroot heq hza ha⟩

end Endpoints

section Density

variable {P : Type u} [Preorder P] {C : Type v} [Fintype C]

/-- Cofinal density retains arbitrarily large height bounds.
    The ordinary density lemma applied to P × Nat absorbs the bound. -/
theorem exists_cofinalColourDenseAbove
    (height : P → ℕ) (selectable : P → Prop) (colour : P → C)
    (descendant : ∀ p n, ∃ q, p ≤ q ∧ selectable q ∧ n ≤ height q)
    (p : P) :
    ∃ q, p ≤ q ∧ ∃ c : C, ∀ t, q ≤ t → ∀ n : ℕ,
      ∃ s, t ≤ s ∧ selectable s ∧ n ≤ height s ∧ colour s = c := by
  have descPair : ∀ a : P × ℕ, ∃ b, a ≤ b ∧
      (selectable b.1 ∧ b.2 ≤ height b.1) := by
    intro a
    obtain ⟨b, hab, hs, hh⟩ := descendant a.1 a.2
    exact ⟨(b, a.2), ⟨hab, le_rfl⟩, hs, hh⟩
  obtain ⟨q, hpq, c, hc⟩ :=
    exists_colourDenseAbove (P := P × ℕ)
      (fun a => selectable a.1 ∧ a.2 ≤ height a.1)
      (fun a => colour a.1) descPair (p, 0)
  refine ⟨q.1, hpq.1, c, ?_⟩
  intro t hqt n
  obtain ⟨s, hts, hs, hcol⟩ :=
    hc (t, max q.2 n) ⟨hqt, le_max_left _ _⟩
  exact ⟨s.1, hts.1, hs.1,
    le_trans (le_max_right _ _) (le_trans hts.2 hs.2), hcol⟩

/-- All of a finite family of colours can be made cofinally dense
    above one stem, even as a single vector colour. -/
theorem exists_cofinalVectorDenseAbove
    {ι : Type w} [Fintype ι]
    (height : P → ℕ) (selectable : P → Prop) (colour : ι → P → C)
    (descendant : ∀ p n, ∃ q, p ≤ q ∧ selectable q ∧ n ≤ height q)
    (p : P) :
    ∃ q, p ≤ q ∧ ∃ cs : ι → C, ∀ t, q ≤ t → ∀ n : ℕ,
      ∃ s, t ≤ s ∧ selectable s ∧ n ≤ height s ∧
        ∀ i, colour i s = cs i := by
  classical
  obtain ⟨q, hpq, cs, hc⟩ :=
    exists_cofinalColourDenseAbove height selectable
      (fun s i => colour i s) descendant p
  refine ⟨q, hpq, cs, ?_⟩
  intro t hqt n
  obtain ⟨s, hts, hs, hh, hcol⟩ := hc t hqt n
  exact ⟨s, hts, hs, hh, fun i => congrFun hcol i⟩

end Density

end SuccessorTree.Block
