import SuccessorTree.Block.FiniteWindowPigeonhole
import SuccessorTree.Block.ParityFatObstruction

/-!
# Covered finite-window replay

The word alphabet need not be the alphabet of the actual one-row front.
Profiles are maps on the finite word window, fixed before the colouring.
For each starred line we require one actual block, coverage of EVERY actual
letter and the star, and a connected overlap certificate for the profiles.
The parent hierarchy may depend on the line. No global M3' duplication,
canonical word-product equality for each actual letter, or Ramsey
hypothesis on the block front is assumed.

The theorem is local. Applications must prove the colour-free cover and
the appropriate relative block/fusion structure separately.
-/

namespace SuccessorTree.Block

universe u v w x y z

variable {Γ : Type u} {Δ : Type v} {ι : Type w}
  {Point : Type x} {Block : Type y} {κ : Type z}

/-- A starred-line input viewed as a member of the bounded word window. -/
def windowEval {N : Nat} (L : StarLine Γ) (hL : L.word.length ≤ N) :
    LineInput Γ → HalesJewett.WindowWord Γ N
  | .base => ⟨L.star, le_trans L.length_star_le_word_length hL⟩
  | .letter e => ⟨L.eval e, by simpa using L.length_eval e ▸ hL⟩

/-- Colour-free, full-front coverage by simultaneous word profiles.

The same block serves every actual letter, even if several letters have
the same underlying successor. The profile evaluations need not equal
canonical products of the actual letters. The cover is of the ENTIRE
front, not just a designated subset of moves. The hierarchy is chosen
with the line; the alphabet and profile index set are fixed. -/
def HasCoveredWindowReplay
    (N : Nat) (wordProfile : ι → HalesJewett.WindowWord Γ N → Point)
    (apply : Block → LineInput Δ → Point) : Prop :=
  ∀ (L : StarLine Γ) (hL : L.word.length ≤ N),
    ∃ (b : Block) (root : ι) (rank : ι → Nat) (parent : ι → ι),
      (∀ a : LineInput Δ, ∃ i : ι, ∃ t : LineInput Γ,
        wordProfile i (windowEval L hL t) = apply b a) ∧
      wordProfile root (windowEval L hL .base) = apply b .base ∧
      (∀ i, i ≠ root → rank (parent i) < rank i) ∧
      (∀ i, i ≠ root → ∃ t t' : LineInput Γ,
        wordProfile i (windowEval L hL t) =
          wordProfile (parent i) (windowEval L hL t'))

/-- One finite covered window suffices for all colours on the actual front. -/
theorem coveredWindowReplayPigeonhole
    [Fintype Γ] [Fintype ι] [Fintype κ]
    (N : Nat) (hHJ : HalesJewett.StarHJWindow Γ (ι → κ) N)
    (wordProfile : ι → HalesJewett.WindowWord Γ N → Point)
    (apply : Block → LineInput Δ → Point)
    (hReplay : HasCoveredWindowReplay N wordProfile apply)
    (colour : Point → κ) :
    ∃ b : Block, ∀ a : LineInput Δ,
      colour (apply b a) = colour (apply b .base) := by
  classical
  obtain ⟨L, hLen, hMono⟩ :=
    hHJ (fun w i => colour (wordProfile i w))
  have hSame (i : ι) (a : LineInput Γ) :
      colour (wordProfile i (windowEval L hLen a)) =
        colour (wordProfile i (windowEval L hLen .base)) := by
    cases a with
    | base => rfl
    | letter e => exact congrFun (hMono e) i
  obtain ⟨b, root, rank, parent, hCover, hRoot, hRank, hLink⟩ :=
    hReplay L hLen
  have hAlign (i : ι) :
      colour (wordProfile i (windowEval L hLen .base)) =
        colour (apply b .base) := by
    generalize hn : rank i = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
        by_cases hir : i = root
        · subst i
          rw [hRoot]
        · obtain ⟨a, a', hEq⟩ := hLink i hir
          have hp : rank (parent i) < n := by
            simpa [hn] using hRank i hir
          calc
            colour (wordProfile i (windowEval L hLen .base)) =
                colour (wordProfile i (windowEval L hLen a)) :=
                  (hSame i a).symm
            _ = colour (wordProfile (parent i) (windowEval L hLen a')) :=
              congrArg colour hEq
            _ = colour (wordProfile (parent i) (windowEval L hLen .base)) :=
              hSame (parent i) a'
            _ = colour (apply b .base) :=
              ih (rank (parent i)) hp (parent i) rfl
  refine ⟨b, ?_⟩
  intro a
  obtain ⟨i, t, hEq⟩ := hCover a
  rw [← hEq]
  exact (hSame i t).trans (hAlign i)

/-- The uniform finite-window axiom: the profiles may be designed afresh
for each window, but the finite alphabet and the finite profile index set
must be fixed BEFORE the Hales--Jewett window is selected. This avoids a
circular dependence of the window on its own number of profiles. -/
def HasCoveredReplay (Γ : Type u) (ι : Type w)
    (apply : Block → LineInput Δ → Point) : Prop :=
  ∀ N : Nat, ∃ wordProfile : ι → HalesJewett.WindowWord Γ N → Point,
    HasCoveredWindowReplay N wordProfile apply

theorem coveredReplayPigeonhole
    [Fintype Γ] [Fintype ι] [Fintype κ] [Nonempty κ]
    (apply : Block → LineInput Δ → Point)
    (hReplay : HasCoveredReplay Γ ι apply)
    (colour : Point → κ) :
    ∃ b : Block, ∀ a : LineInput Δ,
      colour (apply b a) = colour (apply b .base) := by
  classical
  obtain ⟨N, hHJ⟩ := HalesJewett.exists_starHJWindow Γ (ι → κ)
  obtain ⟨profile, hProfile⟩ := hReplay N
  exact coveredWindowReplayPigeonhole N hHJ profile apply hProfile colour

/-- A genuine full-alphabet instance of the old seeded axiom implies the
new covered replay interface with just one profile. A smaller designated
alphabet does not get enlarged by this adapter. -/
theorem hasCoveredReplay_of_seeded
    (wordApprox : List Γ → Point)
    (apply : Block → LineInput Γ → Point)
    (hReplay : HasSeededRealisation wordApprox apply) :
    HasCoveredReplay Γ Unit apply := by
  obtain ⟨seed, hSeed⟩ := hReplay
  intro N
  refine ⟨fun _ w => wordApprox (seed ++ w.val), ?_⟩
  intro L hL
  obtain ⟨b, hBase, hLetter⟩ := hSeed L
  refine ⟨b, (), fun _ => 0, id, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | base => exact ⟨(), .base, hBase.symm⟩
    | letter e => exact ⟨(), .letter e, (hLetter e).symm⟩
  · exact hBase.symm
  · intro i hi
    exact False.elim (hi (Subsingleton.elim i ()))
  · intro i hi
    exact False.elim (hi (Subsingleton.elim i ()))

/-- Local action of constant-padding binary word maps: only the selected
variable position depends on the substituted letter. All other positions
are constants common to both evaluations. -/
def constantPaddingApply (b : List Bool × List Bool) :
    LineInput Bool → List Bool
  | .base => b.1
  | .letter a => b.1 ++ [a] ++ b.2

/-- Even one-gap decomposition cannot supply the missing replay. The
constant-padding monoid (proved to satisfy the structural axioms in the
English note) has this finite parity obstruction. -/
theorem constantPadding_no_fullLine :
    ¬ ∃ b : List Bool × List Bool, ∀ a : LineInput Bool,
      ParityFat.weight (constantPaddingApply b a) % 2 =
        ParityFat.weight (constantPaddingApply b .base) % 2 := by
  rintro ⟨⟨head, tail⟩, h⟩
  have h0 := h (.letter false)
  have h1 := h (.letter true)
  simp only [constantPaddingApply, ParityFat.weight_append,
    ParityFat.weight, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    at h0 h1
  omega

/-- In particular no covered replay with finite word and profile alphabets
can cover the full constant-padding line. The use of Fin 2 makes the
colour type finite. -/
theorem constantPadding_not_coveredReplay
    [Fintype Γ] [Fintype ι] :
    ¬ HasCoveredReplay Γ ι constantPaddingApply := by
  intro hReplay
  let colour : List Bool → Fin 2 := fun w =>
    ⟨ParityFat.weight w % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨b, hb⟩ := coveredReplayPigeonhole constantPaddingApply hReplay colour
  apply constantPadding_no_fullLine
  refine ⟨b, ?_⟩
  intro a
  exact congrArg Fin.val (hb a)

end SuccessorTree.Block
