# Checkpoint XIX — internal fresh-direction boundary transitions

## Scope and evidence

Checkpoint XVIII's exact-head reference run 47544985222 passed 73/73
registered cases (including negative controls), at dfd4b59 with the
pinned Narya 900e3a04 executable. The seven new modules listed below
were accepted locally with that executable in source-only mode, using
the source bundle from the same reference run. Their Git SHA-256 blob
hashes match the checked source bytes. The next exact-head CI run is
an independent verification of the committed result.

XIX internalises the geometry needed by the fresh-direction clauses
of the forward and reverse fillers. It does NOT construct the
full successor, or an unconditional all-dimensional filler.

## 1. A joint-projection obstruction

fresh_root_probe.ny strengthens the generic Root example. Let Square
be Br Edge e e, and let Joint be the pair of both ordinary present
projections of the square. Two square comatches have equal present
projections and different fresh method bodies. More importantly, two
explicit higher cells cube_good and cube_bad have the same boundary,
and their images under the higher action of joint_encode agree by
conversion. Their third-direction method values differ: one is the
degenerate unit type, the other has a fresh Empty-valued field.

The checked declaration

    no_joint_outer_left_inverse :
      (d : Joint -> Square) ->
      ((x : Square) -> eq Square (d (joint_encode x)) x) -> Empty

uses the higher action of the hypothesised inverse homotopy to
equate the third observations, then transports the unit value to
the Empty-valued field. It does not depend on a direct observation
of a fresh method at the square level. It rules out generic
outer reconstruction from both present projections, even if
those projections are supplied together. It does not disprove
joint surjectivity, specialised comparison fillers, or an
assembler taking additional fresh data. The older Root argument
with one projection is retained unchanged.

## 2. Complete-cell/boundary interchange

fresh_boundary.ny distinguishes CompleteFamily(G), whose base
is Cell(G.base) and whose fibre includes both endpoint witnesses
and the interior witness, from boundary_family(G), where the
endpoint witnesses are prescribed in the base.

interchange_base moves a complete new axis across one prescribed
boundary axis. The new endpoint witnesses contain the actual
fresh bridges of the old prescribed faces. The mixed interior
base bridge is exchanged by sym. interchange_eqv is an explicit
fibrewise outer equivalence: the two endpoint witnesses are
retained and the mixed witness is exchanged by sym. All three
equivalence laws hold by reflexivity.

Iterating this gives

    interchange_n :
      (n : Dim) (G : Family) ->
      Rep (CompleteFamily (boundary_n n G))
          (boundary_n n (CompleteFamily G)).

Here Rep is the fibrewise representation interface from XVIII,
not an equivalence of base types. For a FamMap m from CompleteFamily(G)
to H, fresh_boundary maps a complete cell of old *base boundary
states* to a prescribed depth-n boundary in H. No values of the
missing old fillers are needed to compute this base. fresh_observe
extracts the actual observation of a complete cell of old fillers;
fresh_fill supplies the corresponding H observation from FillAt(n,H).

The construction reorders actual boundary data, rather than using
the higher action of a chosen old filler in place of prescribed faces.

## 3. Unconditional uniform fresh nonrecursive packages

fresh_local_uniform.ny instantiates the preceding interface with
the four maps from complete forward or backward comparison cells
to the right or left Actual family. The map bases are the local
specifications and are independent of missing comparison witnesses.
The map fibres use actual_right/left or encode_back on the
given complete cell, with its actual endpoint witnesses.

Actual has an internal all-dimensional filler from XVII. Therefore
the four functions forward_fresh_right, forward_fresh_left,
backward_fresh_right and backward_fresh_left supply their complete
local packages at any internal depth n, on a bridge of arbitrary
prescribed comparison boundary states. They require no comparison
filler at depth n or n+1.

fresh_local_probes.ny checks that the forward and backward right
package types at n=2 agree by reflexivity with the exact historical
cross_right_fill / back_cross_right_fill types, after the explicit
old-axis exchange. This is a type conversion, not an assertion that
the historical and new chosen inhabitants are equal.

## 4. Uniform compatible input decoration

boundary_decoration.ny provides DecoratedFamily(G,I), with base
(s,i) for s in G.base and i in I(s), and the original fibre G.fibre(s).
BoundaryParam retains the complete compatible input cell over the
base bridge. decorate_boundary_rep incorporates that parameter
into the boundary base, preserving the actual endpoint witnesses
and giving the identity fibre equivalence.

ParameterAt iterates this dependent input packing internally.
decorate_n represents the decorated depth-n family by depth-n
boundaries of the original decorated family. Together with
interchange_n it gives FreshParam and fresh_param_boundary:
an arbitrary complete compatible parameter grid can be passed
to a fresh observation/child map while retaining the prescribed
side witnesses. fresh_param_observe extracts the corresponding
value from a supplied complete cell of old fillers.

This does not choose the parameter grid or require an inhabitant
of the old interior. It keeps the compatibility witnesses in
the dependent parameter type.

## 5. Same-depth recursive transitions

fresh_child_uniform.ny instantiates the parameter interface for
the actual child maps. ForwardFreshInput is the pair of B endpoints.
BackwardFreshInput is BackChoice, which includes the A and B
endpoints and the two inverse-image paths. The forward fibre map
uses child_at; the reverse uses back_choice_value, which preserves
the original endpoint comparison data using the earlier path
change construction.

The central checked transition is

    forward_fresh_child :
      (n : Dim) ->
      (x : Cell (base (boundary_n n ForwardFamily))) ->
      FreshParam n ForwardFamily ForwardFreshInput x ->
      base (boundary_n n ForwardFamily)

with the corresponding backward transition. A supplied same-depth
FillAt term can be evaluated at this state, as in
forward_fresh_child_value and backward_fresh_child_value.
These functions are conditional calls, not a proof of the
existence or productivity of a same-depth recursive filler.

fresh_child_probes.ny checks the entire child *base state* at
depth two against cross_child and back_cross_child_at, by
reflexivity. The input tuples are arranged in the old row order,
with the mixed input sym-transposed as dictated by the interchange.
Both checks preserve all four arbitrary supplied side witnesses;
the reverse check includes all supplied inverse-image paths.
No identity of independently selected fillers is asserted.

## 6. Remaining problem

The present-direction projected successors from XVIII, the
unconditional fresh nonrecursive packages, and the same-depth
fresh child state transitions now have internal indexed forms.
This is progress on boundary geometry and local observations,
not yet a dimension-polymorphic higher-codata constructor.

The next target is to connect these parameterised observations
to the actual higher comatch at a variable dimension, including
the dependent reverse comparison: construct the coherent
required-versus-selected parameter grids in FreshParam and
show that their first-component output types share the appropriate
fixed-A boundary, so that the recursive comparison can carry
its equality in the state as in XVI. XVII supplies a uniform
selection path in the complete-cell representation, but the
variable-depth integration with this new child representation is
not yet proved. The final assembly must retain all fresh
observations; the joint Root example prohibits treating even all
present projections as a generic outer-equivalent encoding.

No claim of impossibility in the current Narya language follows
from this example. Nor does the result establish a need for a
language extension. The full successor, guarded/productive
recursive assembly, independent positivity, consistency and
universe stratification, specialised higher bisimulation and
universe fibrancy remain open.

## Reproduction

From fibrancy/tests, use the pinned executable with

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v FILE

for each of fresh_root_probe.ny, fresh_boundary.ny,
fresh_local_uniform.ny, fresh_local_probes.ny, boundary_decoration.ny,
fresh_child_uniform.ny, fresh_child_probes.ny. Each final run
exited zero. Iteration required explicit record type annotations
and correction of axis order in the square probes; the final
source is the checked version. Seven files are registered in
tests.json. Historical reports and sources are unchanged.
