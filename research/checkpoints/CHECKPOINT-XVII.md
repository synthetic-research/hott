# Checkpoint XVII — internal boundary towers and uniform reverse selection

## Status

All six new Narya modules were accepted by the pinned Narya revision
900e3a04 (binary SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d)
in nonmodal parametric mode, using source-only checking and no compiled
cache. The original XVI source bundle was obtained from the private
Actions artifact for run 47542005242. Its verification report records
61/61 expected outcomes, exact head a3d8288, and no uncommitted source.
The six source blobs below match the locally checked bytes.

This is an exact internal reduction of the specialised higher
bisimulation problem and a solution of uniform reverse **selection**.
It is not an unconditional construction of the complete comparison
fillers, Total of the comparison fibres, or universe fibrancy.
The independent productivity, positivity, consistency and stratified
universe obligations are unchanged.

## 1. Complete cell data versus arbitrary prescribed boundaries

Two different transformations are necessary.

For a family of outer-contractible choices P(x), pack_family replaces
the base by Cell(base), whose points consist of a lower endpoint, an
upper endpoint and their bridge. Its fibre consists of the two choices
and a compatible bridge between them. cell_contr uses sigma_contr and
contr_bridge, preserving all compatibility data. Repeated application
packs entire n-dimensional selection data, including its interior.

For a general family G=(S,F), boundary_family instead changes the base
to a record (s0,s1,s2,z0,z1), where s2 is a base bridge and z0,z1 are
arbitrary prescribed endpoint witnesses. Its fibre is

    Br F s2 z0 z1.

Iterating this transformation defines boundary_n for an internal
natural-number index Dim. At depth n its base carries an arbitrary
compatible boundary of an n-cell; only the n-cell filler is missing.
Do not confuse this with the complete-cell pack used for selections.

## 2. Uniform selection is solved at the level of compiler acceptance

uniform_selection.ny proves total_contr : Contr(A) -> Total(A) by
corecursing through contr_bridge. It also defines pack_family_n,
pack_section_n, pack_base_n and pack_over_n. The latter handles a
required section indexed by B-data mapped to a fixed A-base.

reverse_selection_uniform.ny applies this to the existing fixed-A
BackChoiceFibre. For every internal n and arbitrary compatible
B-parameter cell x, BackUniformSelection(n,x) is the complete selection
type over the induced fixed A-cell. back_uniform_selection_path is
an outer equality between required and selected full cells;
back_uniform_selection_total gives Total of their selection type.
The two rfl. checks back_row_family_law and back_grid_family_law
identify the depth-one and depth-two packed fibre types with the
actual row and grid selection types in XVI. These are type conversion
checks; they do not assert equality of the paths chosen by the old
and new algorithms.

No higher comparison filler is required for these results. The
remaining challenge is mapping compatible choices into recursive
comparison states and constructing their full observations uniformly.

## 3. Closed presentations

total_presentation.ny abstracts the existing total_actual_over and
total_weak_over construction. ClosedPresentation(S,F) has a section
choose and an intrinsic higher method next.p. Given a base bridge and
arbitrary endpoint witnesses, next.p represents the relative fibre
by a new state of the left endpoint presentation with an outer
equivalence to the full relative fibre (not to its projections).
total_presented_over carries this representation equivalence in its
recursive state. It gives Total of F(s), with the recursive call
directly in the id.p clause. Actual and WeakActual instantiate this
interface with their existing bridge specifications and equivalences.

This is a sufficient representation-closure criterion, not a claim
that an arbitrary family has such a presentation. The generic
construction has not been independently proved productive.

## 4. The exact internal comparison-filler interface

boundary_tower.ny defines

    AllFillers(G) = (n : Dim) (s : base(boundary_n n G))
                       -> fibre(boundary_n n G) s.

The quantifier over n is internal: this is a single dependent term,
not a collection of external scripts for each numeral.
all_fillers_from_total converts any family-level Total witness into
this term by recursion on n.

For a fixed closed family G, TowerBase(G) packages n and its boundary
state, and TowerFibre(G) is the corresponding filler type.
tower_next represents any relative fibre of this enlarged family by
a state at successor depth. The subtle point is that the endpoints'
dimension indices n0,n1 may not be definitionally identical.
dim_bridge_elim inducts on the actual bridge of Dim, reducing only
this index bridge to the diagonal. It does not identify arbitrary
mathematical endpoint states or witnesses. At the diagonal, the
new state consists of the successor index and the full prescribed
boundary. The equivalence is id_eqv by conversion. The construction
uses no modal discreteness assumption.

comparison_tower.ny instantiates ClosedPresentation for the two
closed families ForwardFamily and BackwardFamily, assuming an
AllFillers term for each. It obtains the original family-level
Total witnesses via total_presented and then uses checkpoint XIV's
fib_bisim_from_total. Conversely the original specialised higher
bisimulation yields both AllFillers terms through the earlier
Total11 criterion and all_fillers_from_total.

The resulting declarations are

    fib_bisim_from_fillers : ComparisonFillers -> FibBisimulation
    fillers_from_fib_bisim : FibBisimulation -> ComparisonFillers

(up to currying of the explicit A,B,e arguments). This is mutual
derivability, not a proof that the two types of witnesses are
equivalent, and not an unconditional inhabitant of either.

The converse construction uses closed ForwardFamily and
BackwardFamily. Do not generalise it to a varying family parameter
without accounting for arbitrary bridges between different families:
tower_next at a fixed G is not a mixed-family closure theorem.

## 5. Connection to the existing fillers

comparison_tower_depths.ny verifies that at zero, one and two the
generic tower has the existing forward and reverse inhabitants.
RelativeState and BoundaryBase, and likewise the square state
records, are nominally distinct; explicit field-preserving adapters
are used rather than assuming equality of their record types.
The square adapters take the parametric action of the one-step
adapter and keep the supplied z0,z1. They pass the original boundary
data, rather than choosing canonical replacements.

## 6. Remaining target

The unresolved claim is now the construction of ComparisonFillers,
two internal dependent functions of n and an arbitrary compatible
boundary. Equivalently, find dimension-uniform successor steps
taking a filler at depth n to one at depth n+1, starting at the
checked depth-zero fillers. The selected local observation packages
and inverse-image coherence have internal uniform constructions;
the missing part is the full comparison assembly, especially
the same-depth fresh recursive method with its arbitrary side faces.

The successor step must not assume that the higher action of a
chosen lower-depth filler agrees with arbitrary prescribed faces.
It must not recover the entire higher-codata value from projections
by an unproved eta law. It must retain all fresh observations, and
justify productivity of recursive calls, including those used to
compute equality of first-component observations.

A cube can be a useful regression for an actual uniform construction,
but additional hand-written finite-dimensional fillers do not solve
the quantified interface.

## Reproduction

Use the repository pinned executable and run from fibrancy/tests:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison_tower.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v reverse_selection_uniform.ny
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison_tower_depths.ny

The last imports the existing square modules and may take longer
than the other tests. All six new modules are registered in
tests.json. The reference CI independently checks the committed
sources and publishes its JSON report. Archived historical reports
are unchanged.
