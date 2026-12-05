# Checkpoint XVIII — dimension-uniform projected successors

## Result and scope

Checkpoint XVII's independent exact-head reference run 47543623276
passed 67/67 registered tests (including expected negative controls)
at cea6e9e with the pinned Narya compiler and no uncommitted source.
The six new modules below were checked locally against that source
bundle and the exact executable (900e3a04; SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d).
All six source blobs match the locally checked bytes. The new complete
reference run must independently check the committed head.

Write FillAt(n,G) for the dependent function filling arbitrary
prescribed boundaries of depth n in G (the individual component
of AllFillers from XVII). The central new result is a *projected*
successor construction:

    forward_projected_successor :
      (n : Dim) -> FillAt n ForwardFamily ->
      (r : base(boundary_n (suc n) ForwardFamily)) ->
      ForwardProjection n r

and the analogous backward construction. There are also versions
after an internally indexed rotation of the boundary directions.
This does NOT produce FillAt(suc n,G), the remaining obligation.
It is a genuine uniform construction of a full ordinary Step
package, including the split dependent child section, in a
distinguished direction, rather than an external family of examples.

## 1. Representations and forward maps

boundary_rep.ny distinguishes two interfaces.

Rep(G,H) maps each base state of G to one in H and gives an outer
equivalence from the complete corresponding H-fibre to the G-fibre.
It need not be an equivalence on base states. Its boundary action
uses the inverse fibre map on both arbitrary prescribed endpoint
witnesses and next on the parametric equivalence to recover the
original full relative fibre. Thus rep_n and pull_fill_n work at
an internal variable depth. No outer eta of codata is used.

FamMap(G,H) instead has only a forward fibre map. Its boundary
action projects all supplied witnesses by the actual map and its
higher action. It cannot pull a filler back to G. map_n iterates
this construction internally. shift_rep is a representation
between boundary_n(suc n,G) and boundary_n(n,boundary_family G);
one cannot assume this variable-depth iteration identity by
judgmental conversion.

product_boundary.ny gives the representation distributing the
boundary operation over a product of independent families,
iterates it, and proves closure of FillAt at the same depth.

## 2. Split dependent sections without a Total hypothesis

split_sections.ny generalises the WeakActual construction while
removing the Total witness from the shape. SplitShape(G) contains
input types A,B, an outer equivalence e:A~B, an observation family
O:B->Type, a dependent comparison Code(a,o) for o:O(e.to(a)),
a map state:A->base(G), and a pointwise representation

    fibre(G,state(a)) ~ Sigma (o:O(e.to(a))). Code(a,o).

SplitValue consists of obs(b):O(b) and wit(a):Code(a,obs(e.to(a))).
A depth-zero G-filler provides such a section by transporting the
first component along e.to_fro and the second along image_coherence.
This is ordinary outer transport of a supplied value; it does not
hide a same-depth recursive codata call.

The crucial lemma split_boundary_rep represents the complete
relative section fibre by a SplitShape over boundary_family(G).
Its input types are the packed input bridges and its pointwise
states include the actual prescribed endpoint pairs (obtained
from the given endpoint sections, pulled back along rep).
The pointwise equivalence uses next and pair_bridge_eqv. The
section equivalence is the actual pack/unpack operation, with
three reflexivity laws; it is not an eta law for higher codata.

Iterating that representation proves

    split_fill_n : (n:Dim) (G:Family) ->
                   FillAt n G -> FillAt n (SplitFamily G).

The construction needs only the supplied depth-n filler, not
AllFillers(G), Total(G), or any greater-depth fillers. Both
dependent components and arbitrary compatible section faces are
retained.

## 3. The actual forward and reverse projected successor

comparison_steps_uniform.ny represents Step and BackStep as the
product of the right Actual package, the left Actual package,
and a SplitValue child section. Forward uses the identity input
equivalence; reverse uses the existing back_input_eqv. The child
pointwise representation is the identity on the comparison fibre,
with the appropriate observation and comparison types.

Actual has Total by XVII and the earlier local construction,
so its fillers are available at every n. The child split family
uses split_fill_n at n with the hypothesised comparison filler.
Product closure and the full Step-package representations yield

    forward_step_fill_n : (n:Dim) ->
      FillAt n ForwardFamily -> FillAt n ForwardStepFamily
    backward_step_fill_n : (n:Dim) ->
      FillAt n BackwardFamily -> FillAt n BackwardStepFamily.

These hold for arbitrary Step/BackStep boundaries, not only
projected comparison boundaries. forward_observe and
backward_observe are FamMaps from the relative comparison family
into these step families; they are deliberately NOT Rep maps.
For a successor comparison boundary r, shift_rep followed by
map_n gives the exact projected boundary. The corresponding
step filler supplies forward_projected_successor and its reverse.

In particular the reverse child-section part does not require a
Total assumption about the full child fibre. The existing uniform
inverse-image selection proof remains useful for fresh recursive
assembly; split_fill_n solves the ordinary projected section by
a different, outer-equivalence-based finite-depth construction.

## 4. Axis rotation

boundary_axes.ny exchanges the two adjacent axes of the double
boundary family, including all four prescribed faces. The base
exchange is involutive by reflexivity, and sym gives an outer
equivalence of the full filler types. rotate_rep moves the
outermost axis towards the innermost by repeated adjacent
exchange and boundary lifting; rotations iterates this operation
at an internal natural-number index. No reconstruction of a
codata value from projections occurs.

projection_axes.ny composes this representation with the actual
projected successor. The four conversion probes identify the
unrotated and once-rotated depth-two projection types with the
original forward/reverse directional package types in XV/XVI.
These are type conversions, not equalities of the chosen fillers,
nor a proof of all permutation group laws for the representation
algorithms at arbitrary internal depth. No assertion of a common
full filler realising the independently selected projections is
made here.

## 5. Remaining induction problem

The target is still the full pair of internal successor functions

    (n:Dim) -> FillAt n ForwardFamily -> FillAt (suc n) ForwardFamily
    (n:Dim) -> FillAt n BackwardFamily -> FillAt (suc n) BackwardFamily.

XVII gave the exact reduction from these functions (with the
available base cases) to unconditional specialised higher
bisimulation. XVIII solves ordinary projected step data in a
distinguished present direction at each n and supplies the
rotation machinery for the other present directions. It does
not solve the complete fresh-direction comatch, including its
same-depth recursive clause, or show that the selected packages
are jointly realised by a single full filler.

A useful next target is an internal assembler for the full higher
codata observations that retains arbitrary supplied faces and
includes the fresh methods, with a controlled recursive state.
The Root counterexample still precludes a generic outer inverse
to the forgetful projection. The specialised eta hypotheses are
not assumed or proved. An arbitrary all-dimensional family of
present-axis projections must not be treated as the entire
higher-codata value.

Independent productivity, positivity, consistency, universe
stratification, and the final universe fibrancy theorem remain
open. No new axioms or holes are used. The six files are
registered in the existing nonmodal parametric test manifest.

## Reproduction

From fibrancy/tests, with the pinned executable:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary_rep.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v split_sections.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v product_boundary.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison_steps_uniform.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary_axes.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v projection_axes.ny

All six final commands exited 0. During iteration a redundant
import of comparison_tower_depths in projection_axes caused the
local run to time out while checking historical square code;
the final source imports the state/directional definitions and
uses field-preserving adapters instead, and its run exited 0.
Historical source and verification reports remain unchanged.
