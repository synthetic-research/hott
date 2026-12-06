# Checkpoint XXIII — one-sided section extension and the collapsing-input obstruction

## Scope and status

This continuation starts from main c44a2b8 (the reorganised XXII
development; standard CI run 47553513388 passed). Four new positive
source modules are checked with Narya 900e3a04, binary SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The baseline fibrancy directory trees match the locally tested source
trees. All four modules were formatted with the pinned compiler and
then checked together source-only with exit zero. The source blobs
in this commit match the checked bytes. Standard CI must check the
99 registered cases at the new head independently.

The goal is the actual one-sided comparison lift from XXII, not a
new equivalent characterisation. XXIII constructs a restricted
one-sided extension of the actual forward projected Step and
identifies a precise obstruction to the obvious unrestricted
pointwise algorithm. It does not construct ComparisonDiagonalLifts.

## 1. The obstruction: independent pointwise choices need not glue

See fibrancy/obstructions/section_lift_obstruction.ny. DiscreteOutput
is the constant family over Unit with fibre Pair Dim (a -> Unit).
It has ordinary right and left lift operations (keep the supplied
witness and use its degenerate bridge) and a chosen section. These
are explicit terms discrete_lifts and discrete_choose, at depth
zero. We do not assert all-depth DiagonalLifts for this example.

For any input type X, discrete_shape(X) is an actual SplitShape
with A=B=X, identity input equivalence, O constantly Dim, Code
constantly Unit and identity pointwise representation. The input
bridge collapse is Gel Dim Unit (a b -> Unit), so every source
dimension is related to the sole target input. Use the prescribed
source observation a -> a and trivial witness.

Suppose a right lift of this section returns target section g and
a compatible bridge w. Evaluating w.obs at the two related inputs
zero and suc zero gives bridges from each to g(()). Constructor
induction dim_bridge_elim produces outer equalities from these
bridges, hence zero = suc zero. Transport in the distinguishing
type family yields Empty.

no_split_right_lift is a checked derivation of Empty from the
claimed ordinary LiftOps of the actual SplitFamily interface.
no_section_right_lift proves the same impossibility for the
specific bridge of ordinary SectionFamily states. These are
positive, nonmodal internal refutations, not expected compiler
failures. In particular generic section lifting cannot follow
from same-depth pointwise LiftOps even supplemented by a chosen
pointwise section or an identity equivalence between the split
inputs. Freely choosing the opposite section does not help if
one target input must be compatible with incompatible source
observations.

This does not refute the actual forward or backward comparison
families: they have special higher structure absent from
DiscreteOutput. It also does not refute closure given all-depth
pointwise lifts, or given additional comparison-specific
coherence. The first attempted stronger discrete-fibrancy
example was not accepted by the compiler's indexed-datatype
elimination; it is not used or registered.

## 2. Constructive extension for contractible input slices

See fibrancy/boundary/section_lifts.ny. A SectionShape consists
of input I and a state map I -> G.base; its fibre is the ordinary
dependent section of the actual G fibres. RightAt and LeftAt
are one-sided lift types restricted to a supplied base bridge.

For a bridge of shapes, write R(a,b) for the input bridge.
Assume each complete source slice

    U(b) = Pair I0 (a -> R(a,b))

is outer-contractible. The contraction includes the related
input and its relation witness, not just the endpoint. Let f
be the prescribed source section. For every b, use the centre
u_b of U(b) and the supplied pointwise right lift of f(u_b.fst)
to choose g(b) together with its compatible bridge. The type
of that bridge is a dependent family over U(b) with g(b) fixed.
Outer transport along the contraction from u_b to (a,r)
supplies the required bridge for every actual related source
input a and witness r. The higher lambda returns the complete
section bridge. section_left is the dual construction under
contractibility of the complete target slices.

Thus the target section is chosen jointly with its bridge,
from the supplied section; no all-boundary filler at the
next comparison dimension is used. This is an actual lifting
mechanism with a sufficient hypothesis, not an eta law or a
claim that every input relation satisfies the hypothesis.

section_boundary_rep distributes a prescribed boundary over a
section by packing the two input endpoints and their bridge.
The pointwise new state includes the two actual prescribed
section values. The fibrewise pack/unpack equivalence has
reflexivity laws; section_rep_n iterates it on internal Dim.
rep_right_at and rep_left_at pull the restricted lift back
through a full fibrewise representation, using the parametric
equivalence and correcting the prescribed endpoint along its
outer inverse law. These transports are of supplied values
and bridge data; no guarded recursive comparison call is
claimed here.

## 3. Actual forward projected Step at every internal depth

See fibrancy/comparison/forward_step_lifts.ny. Forward Step
contains two local Actual packages and an ordinary child
section of full ForwardFibre pairs over ChildInput. Its full
fibrewise representation in ForwardSectionPackage is just the
record/tuple conversion, with three reflexivity laws. Combining
boundary lifting, product distribution and section_rep_n gives
forward_step_lift_rep(n) at variable n.

At that depth let l be the comparison LiftOps for boundary_n(n,
ForwardFamily). For arbitrary bridge of depth-n Step boundary
states whose complete related-input slices are contractible,
forward_step_right_n and forward_step_left_n produce the chosen
opposite full Step witness and its complete bridge, retaining
the prescribed witness. The only use of lifts_from_two_depths
is for ActualFamily, whose hereditary inhabitance has already
been established unconditionally. No next-depth comparison
filler or comparison lift is assumed.

This extends the entire *projected* Step package (both Actual
components and the complete child section). It is not a lift
of the unprojected higher comparison codata, whose fresh
methods still need a construction. The packed input relation
hypothesis has not been established for arbitrary comparison
states, and the reverse dependent split analogue has not yet
been constructed.

## 4. Regressions

fibrancy/tests/section_lift_probes.ny checks both extension
directions for a genuine nondegenerate Gel graph between
distinct input types Dim and Pair Dim Unit. The graph of the
outer equivalence has contractible complete input slices:
the source uses eqv_fibre and the target uses outer equality
elimination. The prescribed source section returns suc a;
the two target-value computation laws hold by rfl.

The same module instantiates both restricted lifts of the
actual forward Step at depth zero, using Unit input types,
explicit fibrancy of Unit from total_contr, the existing
canonical comparison and previously checked forward_lifts0.
The input-slice contractions check by reflexivity. These are
concrete accepted inhabitants of the actual restricted
one-sided lift types, not an assertion of arbitrary state
or variable-depth computation laws.

## 5. Next constructive problem

Do not try to prove generic closure of section lifting using
only independent pointwise lifts: the checked collapsing
input refutation rules that out. Instead investigate
comparison-specific coherence that makes the choices at all
source inputs related to one target input compatible. This
may exploit the supplied comparison witnesses and the
special local contractible inverse-image fibres; the generic
counterexample does not establish that those witnesses lack
the necessary structure. Then handle the reverse dependent
section and the unprojected fresh codata observations. Do not
assume that all actual input relations are graphs or that
all related-input slices are outer-contractible.

The unrestricted ComparisonDiagonalLifts, specialised
higher bisimulation, universe fibrancy and independent
productivity, consistency and universe stratification remain
open. No new axiom or proof hole was introduced.

## Reproduce

From fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/section_lifts.ny comparison/forward_step_lifts.ny obstructions/section_lift_obstruction.ny tests/section_lift_probes.ny

The final combined command exited zero; all four modules are
registered as positive cases in tests.json. The principal
XXII theorem and historical sources are unchanged.
