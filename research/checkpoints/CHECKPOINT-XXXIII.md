# Checkpoint XXXIII — recursive first component of the forward cube

## Result

The complete first fibrancy component of an arbitrary forward depth-three
comparison boundary is now constructed from a full depth-two comparison
section. The twenty methods, including the recursive fresh identity
method, pass the pinned compiler. The actual local providers are
constructed internally. No existing cube witness is an input to this
first-component construction. A separate conditional construction of the
full dependent pair checks all forty methods, but consumes an existing
cube witness for its five fresh methods in each component. It is not an
independent full cube filler. The attempted independent recursive
comparison component remains resource-blocked.

## Direct whole-family exchange

boundary/direct_fresh_axes.ny replaces the evaluation of representation
equivalence witnesses by direct FamMaps. The elementary interchange
reorders the complete axis and the boundary axis; its inverse restores
the full state and fibre including the sym permutation of the relative
witness. direct_interchange and direct_uninterchange iterate these maps
on Dim. Both roundtrip laws are outer equalities of whole family maps
by structural induction. This does not assert judgmental equality with
the previous interchange_n representation.

direct_fresh_boundary and direct_fresh_fill use the direct interchange
for fresh local data. boundary/direct_fresh_parameters.ny adapts the
independent endpoint packer from XXXII to this direct axis map and uses
dec_eval for the actual decorated child state. It does not assert new
roundtrip or naturality laws for that adapted packer.

## Present directional methods from the higher action of a section

For an arbitrary cube boundary q and full square section f, rel f on
q.s2 is a seed over the actual outermost base bridge. The selected
square endpoints of this seed need not equal the independently
prescribed ones. Its outermost present transport, lift and identity
methods nevertheless have the required types in the cube. For the
other two directions use adjacent axis swaps, take the same seed,
and rotate the selected methods back. The checked conversions use
the 312 and 132 permutations respectively. This bypasses the
expensive general Step representation during fixed-dimensional
assembly.

comparison/cube_seed_assembly.ny contains a full conditional test of
the construction. In each component, fifteen present methods come
from the corresponding directional seeds; five fresh methods come
from a supplied full cube. In particular the dependent code's lift
and child types check against the newly assembled first component.
The result is at exactly q, with all prescribed boundary data
unchanged. This verifies assembly of the selected observations,
not the existence of the supplied cube.

## Recursive first component without a supplied cube

comparison/cube_recursive_first.ny constructs cube_recursive_first
at the exact first-component type of the full cube. Its fifteen
present methods use the above seed argument. To avoid unfolding the
expensive concrete local fillers during elaboration, the right and
left providers are explicit arguments. Each returns a full
ActualFamily fibre at the direct fresh local state, so its obs and
wit are linked by the original dependent type. Four fresh methods
take the two complete transport/lift observations from these
providers. The fresh identity method calls cube_recursive_first
directly, under the fresh comatch, on the actual cube child state
constructed from the two independent 27-cell input grids. No cube
filler, code witness at depth three, or recursive result transport
is used.

cube_right and cube_left instantiate the provider types by
direct_fresh_fill and actual_fill_n at depth three. This is the
previous unconditional Total construction for ActualFamily, not
a comparison cube filler. Consequently

    forward_cube_first_from_square
      : (f : FillAt d2 ForwardFamily)
        (q : CubeBoundary) -> cube_first_type q

is checked without a separate local-provider assumption. Its output
is the complete dependent first fibrancy component at the original
prescribed cube boundary. It is not an inhabitant of the whole
ForwardFamily cube fibre. The guarded-looking recursion is checked
by Narya, not independently certified productive.

## Resource blocker

Directly unfolding the concrete fresh local providers inside a cube
comatch did not complete in the earlier attempts. Abstracting those
providers enabled the complete recursive first component to check.
The attempted dependent recursive code used the same fifteen
directional seed methods, the wit fields of those exact providers,
and a recursive fresh identity call at the same child boundary.
The compiler defined the full recursive first component and the
relative, square and cube code types, but did not finish checking
the recursive dependent code within 160 seconds. The observed peak
during the run was approximately 2.72 GB resident memory (RSS in
KiB was about 2,723,800). No type error establishing incompatibility
was obtained. The unfinished source is not committed. The result
does not rule out the construction.

## Verification

XXXII CI run 47620979105 passed all 142 registered cases. The
downloaded verification report records the clean merge verification
commit 510f12e340229bac54ce6da83c736109f5bcec1d3eb36e3c571ef0de27ca2bad
and pinned Narya 900e3a04 SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The exact checked source tree was recovered from checked-source
artifact 15975706648. No dependency reconstruction was necessary.
The direct axis, direct parameter and recursive first modules passed
together with formatting, exit zero, including the concrete provider
instantiation. The separately formatted conditional forty-method
assembly passed its own check. The four committed blobs match the
checked formatted source bytes. The manifest now registers 146 cases.
Temporary incomplete probes and the unfinished recursive code are
excluded. Existing mathematical names, definitions and historical
reports remain unchanged. No new axioms or proof holes are introduced.

Reproduce from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/direct_fresh_axes.ny boundary/direct_fresh_parameters.ny comparison/cube_recursive_first.ny

Check comparison/cube_seed_assembly.ny separately with the same flags.

## Next target

Check the independently constructed dependent comparison component,
particularly by isolating conversion of the first component's
observations rather than repeatedly expanding the full recursive
first comatch. The actual complete cube and reverse cube remain
open, as does a dimension-uniform successor. Independent productivity,
termination, positivity, consistency, universe stratification and
universe fibrancy remain open. PR #6 remains unmerged.
