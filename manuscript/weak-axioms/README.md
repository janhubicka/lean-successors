# Ramsey-first manuscript branch

This directory stores the experimental manuscript changes; it is not a replacement for main and must not be merged with the weak global Ramsey theorem still unresolved.

## 28 November: rebased covered-replay experiment

This working branch has been rebased (squashed) onto main at
`3f5cbbb7342ba884420199737c431d57e0748df8`. The complete old history is
preserved at `archive/weak-finite-window-pre-rebase-20261128`.
The strong successor-tree theorem, its marked type-respecting application
and main's newer exports are unchanged.

See [covered-replay.tex](covered-replay.tex) for the replacement proposal.
It specifies colour-free, connected finite-window profiles covering the
**entire** actual one-row front. The word alphabet and profile count are
fixed before the Hales–Jewett window is chosen; the word evaluations
need not be canonical products of the full insertion letters.
The overlap hierarchy and block may depend on the chosen line.
The generic local theorem and negative control are in
`SuccessorTree/Block/CoveredWindowReplay.lean`, with their exact named
reports added to `scripts/CheckWeakBlockRamsey.lean`.

| Interface | Scope |
| --- | --- |
| `HasCoveredWindowReplay`, `HasCoveredReplay` | proposed structural full-front certificate |
| `coveredWindowReplayPigeonhole`, `coveredReplayPigeonhole` | local pigeonhole conditional on that certificate |
| `hasCoveredReplay_of_seeded` | old seeded M4 with the full alphabet implies the new local certificate |
| `constantPadding_no_fullLine`, `constantPadding_not_coveredReplay` | finite parity regression even for a monoid satisfying one-gap decomposition (English construction) |

The new binary history work in
[`binary-weak-replay.tex`](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-weak-replay.tex)
proves projected full-alphabet replay by recording and uniform twins, and
exact full-map replay inside each fixed-base-successor fibre for every
K_k-free class, k >= 3. Transversal alphabets also have exact replay
by TRAP. The missing property is a single simultaneous cover of the
full-map front. Separate projected or fibre-wise lines do not imply it.
The projected word data are not a left-compatible monoid quotient in
general. Do not claim unrestricted weak Ramsey, A4, or envelope results.

The focused branch CI passed at proof commit
`d45d0ed3717c5b8cddf8eefa1cd507781069b10d` ([run 46190697783](https://github.com/janhubicka/lean-successors/actions/runs/46190697783)).
All 56 exact named axiom reports use only standard Lean axioms, and the
integrity scan passed on 631 Lean source files. This certifies the
conditional local covered-replay theorem and its negative controls,
not the concrete full binary TRAP instance or global weak A4.

The companion project now also has an unmarked full-type Ramsey transfer
for binary free-amalgamation classes with one singleton diagram, using
Zucker's aged-embedding theorem; see
[binary-aged-full-types.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-aged-full-types.tex).
The note [binary-type-extension.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-type-extension.tex)
proves arbitrary-subset extension for the metric and lattice-metric
examples, and proves that fixed-default completion fails for every
one-point extension over a poset base of size at least three.
Adaptive completion alone still does not imply dense-matrix Ramsey.
These results suggest pursuing a replay condition that combines adaptive
extension with a genuine separation mechanism. No experimental branch
should be merged as a completed global Ramsey theorem.

## Functorial lifts (28 November, later checkpoint)

See [binary-functorial-insertions.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-functorial-insertions.tex).
The restrictions of class insertion actions along full-type maps are
surjective by TRAP. Least or greatest adjoint extensions give strictly
compositional sections in free classes, posets and the finite lattice
metric classes. All 112 labelled strong-amalgamation three-colour
triangle palettes now have functorial lifts above suitable roots.
The meet-semilattice test handles 88; the square quotient handles six;
the four remaining representatives are structurally two-part classes
with relatively free pair colours or nested equivalence relations.

`SuccessorTree/Block/FunctorialInsertionLifts.lean` formalises the generic
section, composition and identity statements for these adjoints. Its
six reports passed the focused audit at `58ce156d4149994a10cbefe768e8368ada1363ba`
([run 46195693832](https://github.com/janhubicka/lean-successors/actions/runs/46195693832)):
62 exact named reports passed and 632 Lean source files passed integrity
checks. The concrete adjunctions and annotated history construction
are written proofs, not covered by the generic Lean endpoints.

Recording a full insertion map at each successor yields a closed
annotated history monoid with literal full-alphabet M4 and the
fat-row Ramsey theorem. This is a substantive change of objects:
individual undecorated maps lift, but no fixed annotation of a target
need accommodate every undecorated map into it. The triangle-free
neutral-versus-twin example exhibits the failure. Do not claim the
unmarked TRAP theorem by forgetting these annotations, and do not
merge the weak branch as a completed general theorem.

The companion [binary-aged-full-types.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-aged-full-types.tex)
now proves the unmarked actual-map Ramsey theorem for all finitely
constrained binary free-amalgamation classes, including multiple singleton
diagrams, by anchored coding and neutral-gap lift/return embeddings.
The four exceptional triangle palettes also have unmarked rooted proofs.
This uses the existing aged-embedding theorem and does not establish
covered replay on the general undecorated history monoid.

## Relative next-vertex pigeonhole (29 November)

See [binary-relative-pigeonhole.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-relative-pigeonhole.tex).
The companion note proves a relative next-vertex Ramsey theorem for binary
TRAP with the insertion property and a universal enumerated target. It
uses density of a colour on the tree of class-map extensions, rather
than replay. Singleton full maps (one singleton diagram, empty
insertion root) and underlying extendible pairs follow. In posets
every enumeration is universal, by singleton-domain extension.

`SuccessorTree/Block/RelativeColourDensity.lean` formalises the generic
finite-colour density lemma. The class-map factorisation, fusion,
poset retraction and coding synchronisation remain English proofs.
The full-map problem has been reduced to simultaneous joint extensions
of a finite family with a common distinguished type. A raw poset word
matrix suffices by the prefix retraction. Fixed-width matrices follow
from the original successor theorem; a single root working for all
widths is still open. The weak branch is not a completed general
Ramsey theorem.

## Unbounded-width matrix checkpoint (29 November)

The generic finite-colour density lemma passed focused CI at
`65e0da76b37ce6c05e4d523fce757f9188ba64df`
([run 46204750545](https://github.com/janhubicka/lean-successors/actions/runs/46204750545)):
63 exact reports use only standard Lean axioms, and 633 Lean files
passed the integrity scan.

The companion [binary-relative-matrices.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-relative-matrices.tex)
gives full unbounded-width raw matrices for finite-state colours and
arbitrary multiplicity colours, including a combination of these two.
The finite-state proof uses a minimal ideal of a finite monoid;
the multiplicity proof uses Hales--Jewett and block rearrangement.
These are written mathematical proofs, not yet Lean endpoints.
They do not settle arbitrary ordered-word colours.

A new parity counterexample rules out literal copying of increasing
alphabets when the permitted variable alphabet is that of the
ambient first variable position. More flexible block substitutions
are not ruled out. Metric and triangle prefix retractions now give
the same raw-to-actual reduction as the poset retraction. The companion
binary-type-extension.tex also gives bounded failure certificates
for arbitrary-subset extension in finitely constrained binary
classes; this is not a finite decision procedure for TRAP itself.

## Unmarked endpoint rows (29 November)

The companion [binary-trap-unmarked-rows.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-trap-unmarked-rows.tex)
records only endpoint bases of gap blocks, and retains all possible
class insertion maps between them. Block TRAP gives exact reduction
via endpoints; the ordinary Halpern--Lauchli theorem gives its A.4.
It has exact cone covering by realizations, and the usual unmarked
bounded-envelope hypothesis, not the restricted fixed-annotation one.
A relative vertex theorem works in every endpoint refinement, for
all stems over a protected prefix.

`SuccessorTree/Block/UnmarkedEndpointRows.lean` implements the
abstract endpoint inclusion criterion and cofinal density (including
finite vector colours), with no new source axioms. The class-map
factorization input, actual endpoint-tree construction, Ellentuck
axioms and full envelope/realization arguments remain English proofs.
The individual realization finite-degree theorem is not established.

## Bounded-envelope continuation profiles (30 November)

The new `SuccessorTree/Block/FiniteProfileTests.lean` implements
finite separating tests for a finite indexed family of profiles (at
most the square of its cardinality many witness diagrams), equality
from the tests, and uniqueness of an antichain hit along a decreasing
trace. The manuscript
[binary-trap-profile-spectrum.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-trap-profile-spectrum.tex)
derives the finite family from bounded genuine envelopes, with no
finite forbidden-family assumption. Its class-map, recovery and
ordinary persistent-colour arguments remain written proofs.
The three abstract endpoints are added to the focused audit.

## Least unmarked envelope closure (30 November)

`SuccessorTree/Block/CriticalEnvelope.lean` implements the abstract
least closed superset, monotonicity, idempotence, intersection closure
and exact transport by maps that preserve the critical-level operator.
The companion [binary-trap-envelope-closure.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/binary-trap-envelope-closure.tex)
identifies criticality with failure of a full insertion matching the
remaining selected types, and proves its preservation under class maps
by TRAP. The actual relational criterion and the bounded simultaneous
insertion tests remain written proofs; only the abstract closure laws
and transport are implemented here.

The previous finite profile test batch passed exact-head
[run 46342449980](https://github.com/janhubicka/lean-successors/actions/runs/46342449980)
at `304354e3d0bf0938aa5141207870af1007e79aa4` (69 named axiom reports,
635 files passing the source integrity scan).

## Exact patch base and order

Base source archive: `successor-v20-compact-axioms-sources.tgz`.

SHA-256: `83faf741dec0ff77b25fd1dbd4125bb2af238573e5c8ba96c438a72855aa207a`.

Apply inside the extracted `successor-clean/` directory, in this order:

1. `ramsey-first.patch`: literal weak/strong terminology, finite-profile lemma, conditional bounded-family lemma, exact-core interface markers, explicit strong scope of the established unrestricted results and the envelope section.
2. `ramsey-first-widening.patch`: replace the legacy strong internal-cut proof of map-to-fat widening by a direct weak-axiom proof.

The conversation deliverable `successor-v20-weak-ramsey-first.patch` combines these two patches against the exact base. Apply either the series or the combined patch, not both. Both routes are checked by zero-fuzz replay and byte comparison.

M1 and the full primed-axiom definition remain verbatim. Appendix A and application constructions are unchanged. The envelope section gains only explicit strong scope; its algorithm is not altered.

## Additional weak result: map-to-fat widening

For an admissible map F, write f_i for its restriction through source level i. Set u_0=f_0. For i>0 the new M3 supplies D_i with

    f_i^+ = D_i composed with f_(i-1)^+.

Put p=F~(i-1), q=F~(i). The already proved normalisation forces D_i to fix all levels through p, map p+1 to q, and continue consecutively thereafter. Hence its restriction u_i through p+1 is a legal old-convention fat row and u_i^+=D_i. The fat cuts are

    cut(0)=0, cut(i+1)=F~(i)+1,

and the row-completion product through i is exactly f_i^+. Its pointwise limit is F. The root seed need not be fixed. This proves the existing map-to-fat surjectivity statement from the weak completion/factorisation/fusion package; neither arbitrary internal cuts nor duplication are used.

This is an English proof, not a newly compiled weak-record constructor. Its previous strong green marker is replaced by an interface marker. It does not prove that geometric reduction projects to algebraic right factorisation, and does not prove A4.

## Checked versus pending

The generic M4 Ramsey core is kernel-checked at `70ae3b4e71de18d16dae2276a389574fc05da7d9`, focused run `39128732027`. All seven named reports passed. See `docs/weak-axioms-ramsey-first-20261018.md` for exact scope and audit evidence.

Next: relative whole-frontier representation in finite boundary batches, common-base/colour compatibility, persistence, and fusion covering every extension. Finite profile homogeneity is not by itself homogeneity of an infinite A4 front. The genuine parity-monoid counterexample prevents silently dropping these issues from the unrestricted shape theorem. No new axiom is being inserted here to restate the desired conclusion.
