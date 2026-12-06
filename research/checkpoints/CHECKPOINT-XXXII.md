# Checkpoint XXXII — independent fresh endpoint grids and the cube experiment

## Objective and outcome

Continue the prescribed-bridge investigation on PR #6. Attempt an actual
depth-three forward filler from a depth-two section, rather than another
sufficient criterion. The full cube comatch did not complete within the
local resource bounds. The new checked mathematical result is a
dimension-uniform, invertible representation of the fresh identity
method's two independent endpoint grids, and its naturality under the
actual inverse-image maps in the reverse comparison. This is useful for
the cube construction, but not a completed successor or one-sided lift.

## 1. Independent endpoint grids

Let x be a Cell of the depth-n base of G. Its lo and hi are complete
prescribed boundary states and mid is their actual bridge. For a
parameter family I on the original G base, the two independent complete
parameter grids are

    ParameterAt n G I x.lo * ParameterAt n G I x.hi.

No bridge of I between the two fresh endpoints is required: the id
method quantifies over two independent inputs. FreshEndpoints G I
associates the pair of the two endpoint parameter types to a base cell.
The existing FreshParam construction iterates its boundary after
interchanging the fresh axis with the prescribed axes.

boundary/fresh_input_pair.ny constructs pack_fresh_endpoints and
unpack_fresh_endpoints, with the exact same base x. At successor depth
interchange_base reorients the three constituent cells, then the
recursive function is used on the two endpoint components and its
actual higher action on the interior component. unpack reverses the
grouping of these components. Neither operation adds an input or
replaces a supplied boundary value.

pack_fresh_round and unpack_fresh_round prove both outer roundtrip
equalities by structural induction on Dim. The endpoint equalities
and their actual relative equality are combined with packed_cell_path.
These are equalities of complete grids, not only projected vertices.
No function extensionality or outer equality of codata is used.

pack_fresh_natural proves that for any pointwise dependent map I -> J,
mapping the packed grid is outer-equal to packing the two separately
mapped endpoint grids. Its successor case applies the same compatible
three-component path construction. The map is arbitrary, not required
to be an equivalence.

## 2. Actual forward and reverse child inputs

comparison/fresh_child_endpoints.ny uses the new packer with I(s)=s.B
on ForwardFamily. This gives the exact existing ForwardFreshInput
parameter type after packing, and thus the actual child boundary via
forward_fresh_child. The value evaluator uses an explicitly supplied
FillAt n section. This is not a higher-dimensional filler obtained
from lower-dimensional data.

For BackwardFamily, use I(s)=s.B and J(s)=s.A. The independent inverse
grids are computed by param_map_n on each endpoint with s.e.fro.
back_endpoint_inverse_law is the specialised naturality theorem: the
existing back_fresh_inverse on the paired input is outer-equal to
packing the two independently computed inverse grids. This retains
every higher cell, rather than just the images of the vertices.
The existing BackFirstRequest and BackPathCompare interfaces can now
be supplied from the two independent B grids, with their earlier
dependent alignment and inverse paths unchanged. The latter
comparison section is still an explicit input.

## 3. Attempted full forward cube

A temporary, uncommitted experiment attempted a twenty-clause first
fibrancy comatch over an arbitrary depth-three ForwardFamily boundary.
The fifteen present methods were intended to use the three
directional Step projections from a supplied depth-two section; the
four fresh local methods were intended to use forward_fresh_right
and forward_fresh_left at depth three; the fresh identity method
was intended to recurse on the actual depth-three child boundary.

The first directional methods, including the dependent child input
with eight explicit implicit boundary arguments, passed in a probe
with the remaining clauses left as holes. This probe is not a proof
of the full first component. The initial all-clause check, a variant
with the directional packages passed as explicit arguments, and a
variant with direct adjacent axis swaps instead of the general
representation rotations did not complete. In the latter experiment
the process reached approximately 2.57 GB resident memory and had
used about two minutes of CPU/wall time at the final observation
before termination. The process was stopped deliberately; there is
no verified type mismatch or refutation of the cube construction
from that timeout. A smaller fresh-local comatch probe also consumed
substantial resources without completing. No holes, unverified
comatches or temporary experiment sources are committed.

The checked packer replaces the explicit fresh input expression
containing 27 pairs at cube depth by a structural operation on two
complete input grids. It reduces the amount of explicit input
construction in the prospective fresh identity clause. It is not
yet demonstrated to resolve the elaboration cost of the entire cube,
and the other two directional conversions and fresh-method
conversions have not all been checked in a complete comatch.

## 4. Verification

XXXI CI run 47619322490 passed all 140 registered cases. The
downloaded report records clean verification commit
2999126ea0763dd95d90139ac8ea1aa199a2222fc51afea9e2ae9fff4c171602
and pinned Narya 900e3a04, executable SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The complete source tree was recovered from the checked-source
artifact 15974857580, not reconstructed dependencies. Both new
modules were formatted and checked together against this tree
using the exact pinned executable. The final combined check
exited zero, and the committed Git blobs match the checked
formatted source bytes. The manifest registers 142 cases.
No old mathematical names, proof bodies or test expectations change.

Reproduce from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/fresh_input_pair.ny comparison/fresh_child_endpoints.ny

## Next target

Continue the cube experiment with the simpler fresh input
representation and isolate expensive native higher conversion checks.
The aim is a full depth-three witness preserving every prescribed
face, and then a route from its method-by-method construction to
the uniform successor, not additional equivalent statements of
the goal. The first component, dependent comparison component and
their joint boundary conversions remain necessary. Neither
ComparisonDiagonalLifts nor fixed-base higher transport nor
independent productivity or consistency is established.

No new axiom or proof hole is introduced. PR #6 remains unmerged.
