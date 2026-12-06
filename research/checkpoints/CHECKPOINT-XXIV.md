# Checkpoint XXIV — fibrant input slices and dependent one-sided section transport

## Scope and evidence

Continue XXIII on the existing one-sided-lifts branch. The preceding
CI run 47555088665 passed all 99 registered cases on its clean PR
verification tree (head 67b3a58). The ten new modules below were
formatted and checked together locally with pinned Narya 900e3a04,
binary SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The final source-only check of the formatted bytes exited zero,
with no error, bug, axiom or hole diagnostics. All ten committed
source blob hashes match those bytes. The new manifest registers
109 cases; standard CI will verify the new head independently.

The principal result of XXII is unchanged. This checkpoint gives
unconditional fibrancy and hereditary inhabitance of actual
input slices, and a mechanism that solves section alignment when
the relative output has fibrancy. It does not construct
ComparisonDiagonalLifts.

## 1. Fibrant relation slices

In fibrant_slices.ny the state consists of A, B, a bridge R
between the types, fibrancy witnesses Af and Bf, a bridge Rf
between those witnesses over R, and b:B. The slice is

    Slice(s) = Pair A (a -> R a b).

Its centre is (Rf.trl b, Rf.liftl b). For a bridge of such
states with arbitrary supplied endpoint slice witnesses, the new
state has A and B equal to the respective relative input types.
The new relation is the axis-exchanged relative relation at the
two supplied relation witnesses; the new fibrancy data uses the
actual id observations of Rf and the endpoint fibrancy witnesses.
The full relative slice is equivalent to the slice at this new
state by explicit pair conversion and sym, with three reflexivity
laws. Thus the fixed-signature ClosedPresentation produces Total
of every source slice. The dual construction holds for the target
slice.

This is hereditary inner inhabitance, not outer contractibility.
In particular it supplies a bridge from any member to the chosen
centre and actual fibrancy of the slice. It does not turn these
bridges into outer equality. XXIII's collapsing-input obstruction
for arbitrary input relations remains valid.

## 2. Dependent sums and functions

fibrant_sigma.ny constructs actual isFibrant(Pair A P) from
isFibrant A and a family of fibrancy witnesses of P. In a bridge of
states, first lift the prescribed base endpoint; then lift the
dependent fibre endpoint over the chosen base bridge. The child
state is the relative dependent sum, with its full fibre
equivalence and fibrancy data supplied by id observations. This
gives a ClosedLiftPresentation and hence the fixed-signature
fibrant_sigma, fibrant_pair and fibrant_inputs constructions.

fibrant_pi.ny constructs actual isFibrant(Pi A P) under the same
hypotheses. The new right extension works as follows. Given a
source section f and target input b, choose the centre v of its
complete source-input slice. Lift f(v.fst) using the supplied
pointwise fibrancy over v.snd, obtaining g(b) and a lift witness.
For any actual related input u=(a,r) in that slice, obtain an
inner bridge p:u~v from slice_total.

Keep g(b) fixed. The family of relative output types over this
slice is

    H(z) = R_P(z.snd)(f(z.fst), g(b)),

where R_P is the actual bridge of output families. The supplied
pointwise fibrancy data gives a fibrancy witness of H(z) by its
id method at the two prescribed output endpoints. Transport the
already obtained lift witness backwards along p using the
higher action of this family of fibrancy witnesses. This supplies
the required bridge at u. The left lift is dual.

The relative section is represented by a dependent function over
Inputs (the pair of inputs with their relation witness).
fibrant_inputs gives its input fibrancy, and the actual higher
action of the output fibrancy family gives its relative-output
fibrancy. pi_bridge_eqv represents the entire relative section.
These three methods form another ClosedLiftPresentation; the
interpreter constructs fibrant_pi without a variable-dimensional
comatch.

This is an actual extension mechanism, not a new equivalence
criterion. Crucially, it uses the relative-output fibrancy
witnesses, not just ordinary pointwise LiftOps. There is no
generic transport of arbitrary families along inner bridges.

## 3. Actual forward Step input slices at all depths

fibrant_domain.ny packs a family of input types over boundary_n
and lifts a supplied family of fibrancy witnesses by structural
recursion on Dim. At each step the packed domain is Inputs,
with fibrancy obtained from the preceding construction and the
actual higher action of the supplied witness family. Its map
equalities under Rep, section and product representations are
proved by induction using outer.ap on the whole type maps,
without outer function extensionality.

step_input_fibrancy.ny identifies the resulting packed map with
XXIII's exact forward_step_input map at variable internal depth,
by composing the checked equalities of maps. At the base the
ChildInput fibrancy comes from the actual supplied endpoint B
fibrancy witnesses. Reindex the dependent family of fibrancy
witnesses along the map equality.

Consequently forward_step_input_fibrant and both
forward_source_slice_total and forward_target_slice_total hold
for all actual forward Step boundaries at every internal
dimension, without any assumption of comparison lifts or
comparison fillers. This is stronger information about the
actual input relation than was available in XXIII, but it does
not prove XXIII's outer-contractibility hypothesis.

## 4. What same-depth lifts actually supply

section_coherence.ny defines the whole right choice over each
related input: an opposite output together with the full
relative lift at that input. Given ordinary pointwise LiftOps
and Total of the input slice, apply the higher action of the
choice function to a bridge to the centre. The result is a
coherent square of complete choices, including the target edge
and the lift witness, not merely a path between projected
outputs. There is a dual left construction.

forward_child_right_square and forward_child_left_square
specialise this to the exact XXIII forward Step representation
with its prescribed section. They require only comparison
LiftOps at the same depth. No next-depth comparison filler is
used. The target edge need not be degenerate; the square alone
does not give the relative witness with the centre's chosen
target held fixed. That is the missing rebase operation.

With the stronger hypothesis of full pointwise comparison-fibre
fibrancy at the given depth, forward_step_fibrant_n constructs
actual fibrancy of the projected Step fibre by fibrant_pi and
dependent sums, the unconditional Total of the Actual
packages, and the existing full Step representation. Its
ordinary lift operations give forward_step_fibrant_lifts at
arbitrary depth. This removes the outer-contractible-input
restriction, but is not a proof of a successor from ordinary
comparison LiftOps alone.

## 5. Reverse dependent split sections

fibrant_split.ny constructs a split section lift from full
pointwise fibrancy and the fibrancy of the paired input domain.
Convert the prescribed split section to its complete pointwise
dependent pairs and use pi_right or pi_left. The chosen paired
section gives the split observation over the other input via
the input equivalence, and the witness is corrected using
image_coherence. split_from_pairs_path proves pointwise outer
equality of the complete dependent pair. Correct the freely
chosen endpoint of each paired relative witness using that
equality; then apply the full boundary-shape reconstruction
and split_boundary_eqv. No outer function extensionality,
equivalence of function spaces by pointwise equality, or
assumed reconstruction of higher codata is used.

backward_step_fibrant.ny gives a full representation of the
actual projected reverse Step at every internal depth,
carrying fibrancy witnesses for both packed domains. At depth
zero these follow from the supplied B and A fibrancy data;
the successor uses fibrant_inputs and the actual higher action.
Thus the domain fibrancy is unconditional in comparison lifts.
With full pointwise comparison-fibre fibrancy at depth n,
backward_step_fibrant_lifts constructs the complete projected
reverse Step extensions, combining the split section algorithm,
the two unconditional Actual lifts and full representation
pullback. This is not yet a lift of the unprojected comparison
codata.

## 6. Regressions and limitations

fibrant_section_probes.ny contains six reflexivity checks:
the two slice centres compute to their prescribed transport/lift
pairs; the two dependent-function lift methods compute to the
implemented operations on arbitrary bridges of PiState; and the
actual forward input map converts at zero and bridge depth.
At variable depth the map equality is outer, not asserted
judgmental. The reverse construction is typechecked; no new
concrete reverse computation-law probe is claimed.

Iteration corrected an axis exchange in the slice child
equivalence and explicit imports. An intermediate alternative
forward representation was superseded by the exact existing
input-map equality construction. The final source uses the
latter, with all ten formatted sources checked together.

The precise remaining section problem is to obtain transport
in the relative-output family with the opposite comparison
witness fixed, using ordinary comparison lifts or the special
comparison structure rather than assuming full pointwise
comparison-fibre fibrancy. The new input Total witnesses and
same-depth choice squares do not supply this operation alone.
The full fresh higher-codata assembly also remains open.
Independent productivity, consistency, universe stratification
and universe fibrancy remain unestablished. No new axiom or
proof hole was introduced.

## Reproduce

From fibrancy/, with the pinned compiler:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/fibrant_slices.ny boundary/fibrant_sigma.ny boundary/fibrant_pi.ny boundary/fibrant_domain.ny boundary/section_coherence.ny boundary/fibrant_split.ny comparison/step_input_fibrancy.ny comparison/forward_step_fibrant.ny comparison/backward_step_fibrant.ny tests/fibrant_section_probes.ny

The principal criterion and earlier mathematical sources and
historical reports are unchanged.
