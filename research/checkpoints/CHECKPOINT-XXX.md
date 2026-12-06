# Checkpoint XXX — same-boundary calibration and self-cancellation coherence

## Result and scope

XXIX constructs a complete comparison between newly chosen endpoints
at arbitrary depth, but may change the prescribed base bridge by acting
on unchanged-endpoint side faces. This checkpoint develops the
calibration data needed to align such faces: self-cancellation is
observationally the identity; two independently prescribed full
comparison witnesses over the same boundary supply an actual relative
identity comparison between their first witnesses, with literal identity
codes at both endpoints. The latter does not choose a replacement first
bridge, unlike XXVIII. The paired action and compatible normalization
boundary data are constructed uniformly in internal dimension.

This is not a new equivalent criterion, but also not a construction of
the desired arbitrary fixed-base-bridge lift. Two full witnesses on
the same boundary are inputs to calibration. The operation does not
create a missing witness at that boundary.

## 1. Self-cancellation normalizes observationally

comparison/self_cancellation.ny defines pair_cancel_self by path
induction. A path of complete dependent pairs to a selected pair,
followed by its inverse, has the reflexive PairCode, with both proof
components included. This uses no uniqueness of identity proofs.

For an actual FibIso A B e Af Bf code w, common_source_self_obs
constructs

    CodeObsEq (IdentityCodeState B Bf Bf)
      (fib_common_source A B e Af Bf Bf w w)
      (fib_id_compare B Bf).

The two local fields apply pair_cancel_self to the exact local pair
path used by common-source cancellation. The recursive field uses the
actual relative child and next equivalence, with the same comparison
code used twice. The dual common_target_self_obs uses the reverse
local specifications and recurses at the aligned image inputs via
next_at and id_compare_at. Both laws compare complete local proof
pairs, not just their projected equality witnesses.

The new negative control bad_self_cancellation tests the corresponding
outer equality by reflexivity. It rejects with E0401, unequal head
constants fib_common_source and fib_id_compare. This is a conversion
rejection, not a refutation of a propositional outer equality.

## 2. Prescribe both first bridges, not just their endpoints

comparison/relative_calibration.ny specializes the self-cancellation
and its observational normalization to the full forward and reverse
fibres. Given any actual RelativeState r and two independently supplied
w,v : RelativeFibre r, both have the same mathematical type bridge,
equivalence, fixed source fibrancy and full endpoint comparison
witnesses. Taking the higher action of fib_common_source gives a
relative identity comparison between w.fst and v.fst, whose endpoint
codes are the self-cancellations of the shared endpoint comparisons.

forward_relative_calibration uses XXVII's replace_code_bridge with
the new self-cancellation observations. Its output has exactly type

    Br FibIso r.s2.B r.s2.B (rel id_eqv r.s2.B)
      w.fst v.fst
      (fib_id_compare r.s0.B r.z0.fst)
      (fib_id_compare r.s1.B r.z1.fst).

The two independently given first bridges and the mathematical bridge
are unchanged; only the endpoint codes of the identity comparison
are replaced. Both are literal identity comparison terms in the
result type. No replacement fibrancy bridge is chosen and no square
filler is used to create the calibration. The backward construction
is the new-to-old orientation used for precomposition, with both
first bridges likewise supplied.

This eliminates one boundary-code alignment assumption for comparing
two already available full relative witnesses. It does not establish
a relative identity comparison for an arbitrary first bridge for
which no full comparison witness is available.

## 3. Paired packing of independently supplied cells

boundary/twin_boundary.ny defines TwinFamily G, the pair of G fibre
values over the same G state. At every additional boundary axis,
the shared state and each prescribed lower witness are retained;
the latter is duplicated into the two endpoint fields. The independent
interior values remain the two supplied relative witnesses.

twin_pack_n takes TwinFamily(boundary_n(n,G)) into
boundary_n(n,TwinFamily G), with both complete projection map laws.
The higher action twin_apply_n of an actual map out of TwinFamily
has the two corresponding projection laws, including the dependent
fibre data, by induction on Dim using outer.ap on complete maps.
twin_apply_diagonal_n checks its compatibility with the diagonal
action, not merely pointwise equality of chosen output values.

No all-boundary fillers or arbitrary higher face substitutions
are used.

## 4. Arbitrary-depth calibration and compatible normalization data

comparison/calibration_tower.ny defines IdentityFamily over Type,
with fibre the dependent triple (f,g,k) of two fibrancy witnesses and
their full identity comparison. The actual forward calibration maps
a pair of full forward comparison witnesses to its two first witnesses
and their common-source comparison; the reverse orientation uses
common-target cancellation from the second to the first.

forward_calibration_n and backward_calibration_n apply these maps
to the two complete actual witnesses on the same boundary at arbitrary
internal depth. The four first/second map equalities show that both
projected first witnesses are those of the supplied complete cells,
including the original shared projected boundary. The equalities are
outer equalities of entire family maps at variable n.

NormalizationFamily retains a fibrancy witness, its identity code
and its CodeObsEq normalization to the literal identity code.
The two projection maps return respectively the raw and literal
identity calibration. forward_normalization and backward_normalization
construct this data directly from an actual comparison witness.
The diagonal map equalities identify raw diagonal calibration with
the raw projection of this normalization, through arbitrary depth.
In particular the base of the calibration of two independent
interior witnesses equals the raw projection of the boundary of the
normalization family. forward_calibration_aligned and its dual
reindex the full calibration along this checked equality, so the
output is over the exact raw boundary obtained from compatible
normalization data on every prescribed face. There is no inference
from unrelated individual normalization choices to a coherent grid.

The four projection laws apply to the original raw calibration map.
The aligned value is transported along its base equality, and no
judgmental equality of the transported value is claimed.

At bridge depth Section 2 explicitly implements the change from the
raw self-cancellation endpoint codes to literal identities. At
arbitrary depth the compatible normalization data are now available,
but the conversion of the entire calibration to the independently
normalized boundary is not established. In particular the existence
of a calibration between two existing witnesses is not existence
of either witness, and the new maps cannot be used as a successor
filler for the principal criterion.

## Verification and provenance

Previous XXIX standard CI run 47614465761 passed all 132 registered
cases, including the actual XXVIII integration. Its downloaded report
records the clean verification tree
f7f44266edce4eb7a1b2d679007b0f40e44015fcffd7bccdf45171caa6dd7e0c
and pinned Narya 900e3a04 executable SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.

The local workspace still uses the archived XXII flat source layout.
For this iteration the definitions used from identity_comparison,
code_observations, code_boundary_rebase and rebase_tower were
reconstructed locally from the actual current source definitions,
retaining their relevant proof bodies and types; unused declarations
and imports were omitted. These temporary dependency files are not
committed and do not substitute for checking the complete current
branch. The four new positive source modules were checked together
after formatting, exit zero, using the pinned compiler. The negative
control rejects at its intended E0401 conversion, after correcting an
explicit missing import in the initial probe. All five committed blobs
match the formatted locally tested files with import paths adapted to
the actual subject layout. Exact-head CI checks them against the real
full dependencies and verifies formatting. There are now 137 registered
cases. No existing mathematical source or historical report is changed.

Reproduction from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/twin_boundary.ny comparison/self_cancellation.ny comparison/relative_calibration.ny comparison/calibration_tower.ny

Run tests/negative_self_cancellation.ny separately with the same flags
for the expected conversion rejection. No new axiom or proof hole is
introduced.

## Next constructive obligation

The actual same-boundary calibration and its compatible diagonal
normalization data should be used to replace the unchanged-endpoint
side faces of the XXIX patch without changing their complete original
values. The remaining key step is an arbitrary-depth normalization
extension for the raw calibration, preserving both prescribed first
witnesses and every specified lower face, and then a construction
of the actual patch on the varying slice states. Neither this
extension nor the general fixed-opposite relative transport nor
ComparisonDiagonalLifts is proved here. Independent termination,
positivity, productivity, consistency and universe fibrancy remain
unestablished. PR #5 remains open and unmerged.
