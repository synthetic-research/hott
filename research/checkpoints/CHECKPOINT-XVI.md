# Checkpoint XVI — reverse directional assembly (candidate)

Status: **unexecuted research continuation**, based on PR #1 head
`5508a9e9991f849e0889715bafb59bb745fb91e6374cb062a63ffe09d5038efc`.
No archived report or inherited source was changed. The two new files are
registered in tests.json for nonmodal parametric current-source checking.
No new checker acceptance, productivity, consistency, or universe fibrancy
is claimed.

## Mathematical distinction

The forward step has a single child input type indexing both components.
In the reverse step, write X = BackAInput(r), Y = BackBInput(r), and
g = back_input_eqv(r).to : Y -> X. A child section consists of

    obs : (a : X) -> BackChildObs(r,a)
    wit : (b : Y) -> BackChildCode(r,b,obs(g(b))).

The reverse square cannot be obtained by replacing ForwardState with
BackState in the forward child construction: the observations need values
at arbitrary a, but FibIso compares at b and its inverse image g(b).
The definition of FibIso itself retains this asymmetry, even after
inverting the equivalence. No definitional involutivity of inverse_eqv is
assumed.

## Candidate result 1: nonrecursive directions

back_direction_fill.ny adapts the boundary reorientation in direction_fill.ny
to BackRelativeState and BackRelative. The two LocalSpec families are
back_right and back_left. Their bridge fillers use total_actual_bridge_by_rel;
their cross-square fillers use square_actual and preserve all four supplied
observation edges. This does not require a Total witness for BackFibre.

The actual dependent square type is BackSquareType(q), not the product
of its directional observations. In particular, it is not justified to
recover a square from those observations by a generic outer eta law.

## Candidate result 2: projectable child bridge

back_child_fill.ny proposes a direct bridge of BackChildSection over
arbitrary r0, r1, r2 and arbitrary endpoint witnesses z0, z1.

For each coordinate of the child input, use the existing Selection type
(selections.ny). At fixed A-boundary a0, a1, a2, this type records a
compatible B-boundary and inverse-image paths. selection_contr proves
contractibility; selected_boundary chooses the image under e.to, while
required_boundary at a = e.fro(b) uses b and reflexivity. selection_path
connects the two.

Given selections u and v for the two input coordinates, form a child
BackRelativeState with:

* child A determined by the fixed A-input;
* child B determined by the selected B-input;
* child equivalence next_at, with the two explicit inverse-image paths;
* endpoint observations obtained from z0.fst.id and z1.fst.id;
* endpoint comparisons obtained via id_compare_at, at precisely those
  paths, not newly chosen canonical endpoint witnesses.

Applying back_canonical to this child state gives a pair of a fibrancy
bridge and a comparison bridge. Denote its first component by H(u,v).
The target type D of H does not depend on the choice of B-boundary.

Define obs using the selected image boundaries. At a supplied B-input,
define the comparison first with required boundaries; its type is then
the expected BackChildCode at H(required). By ap_two on the two
selection_path proofs, obtain

    H(required) =_outer H(selected).

Transport the comparison witness along this path in the dependent
BackChildCode family. This is a local path arising from contractible
inverse-image choices, not an outer equality between arbitrary fibrancy
witnesses. In particular, it does not assume BackEta, FibreEta, or a
Total witness for the whole child fibre.

back_step_bridge_fill, back_first_step, back_second_step assemble the
result with the two nonrecursive packages. The candidate is concrete
Narya source without new axioms or holes; elaboration and the claimed
definitional identifications still require execution. In particular
check the reductions of back_input_eqv.to on bridges, next_at at
reflexivity, and the exact dependent transport family P.

## Remaining fresh-direction recursive square

The new files do not define fill_back_square. Each component has
15 methods as in square15.ny. The present-direction packages propose
the inputs for the two groups of five projectable clauses. The
fresh-direction trr, trl, liftr, liftl have local cross-square packages.
The two fresh-direction id clauses still need a compatible child-square
assembly, with the second dependent on the first.

The next experiment is to generalise the contractible selection argument
to a square of child input boundaries. Fix the A-input square. For each
coordinate, consider compatible B data and paths from e.fro(B) to A at
all vertices, edges and the square. Use the parametric action of
eqv_fibre for inverse_eqv and contr_bridge to prove contractibility
of the complete selected-boundary type; retain all four side witnesses
when constructing a BackSquareState. The required and selected inputs
must be connected within that type. Use the resulting path to reconcile
the witness indexed by B with the observation indexed by A.

A successful construction must explicitly compare its boundary
projections against the original side sections; an arbitrary choice of
new canonical side fillers is not a valid replacement. In particular,
no argument here establishes that recursive calls below outer.tr or
inside ap_two are productive. The fresh recursive clauses may require
carrying the chosen boundary and path in the recursive state, analogous
to direct_backward_lift_at. A compiler-accepted recursive definition
alone will not settle this metatheoretic question.

Do not claim an internal Total or higher bisimulation from finitely
many externally constructed squares.

## Reproduction

From the branch root with the pinned Narya executable:

    python3 verify.py check /absolute/path/to/narya --suite fibrancy

For a first local iteration:

    cd fibrancy/tests
    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled back_child_fill.ny

The pinned compiler was unavailable in the environment used to author
this continuation (no executable installed, and the upstream download
could not resolve DNS). The new files have not been run. The current
source check is separate from the historical replay at the import tag;
do not overwrite or reinterpret the XV reports.

## Source anchors

* backward_step.ny: BackChildSection, encode_back, back_canonical.
* direct_back.ny: the existing bridge-level selected/required-boundary
  construction and the dependent transport in direct_backward_lift_at.
* selections.ny: Selection, selection_contr, selection_path.
* uniform_local.ny: total_actual_bridge_by_rel, square_actual.
* square15.ny: forward arbitrary-boundary assembly; not a reverse theorem.

## Continuation: coherent square of selections

back_square_selection.ny is a new, unexecuted candidate for the selection
lemma needed by the fresh recursive clauses. For an A-boundary p, define
S(p) = BackPickAt(p). For a bridge p2 between p0 and p1, use the full type

    sum (u : S(p0)), sum (v : S(p1)), Br S(p2,u,v).

The last component is the dependent bridge of the entire Selection
package; it shares corners and records the transverse edges and interior.
It is not a product of independent choices for each edge. The existing
selection_contr yields contraction of each S(p); its parametric action
supplies a bridge between the contractions. contr_bridge supplies
contraction of the last component at arbitrary u,v, and two applications
of sigma_contr contract the full square-selection type. This argument
needs neither fibre eta law. The candidate required and selected square
values are constructed using the parametric actions of the corresponding
one-dimensional maps. back_required_selected_path joins them inside the
full square-selection type. back_square_selection_transport states the
resulting dependent transport for any observation H with fixed codomain.

This isolates the path construction from the still-open construction of
H by recursive square assembly. In particular, it does not assert that
H exists, that a supplied comparison has the required boundary, or that
transport of a recursive output is productive. Both the candidate and
its predecessor still need pinned Narya checking.

## Continuation: child-square boundary construction

back_cross_child.ny defines a candidate BackChoice family over the
witness-independent BackSpecState. Each element consists of an A-input,
a B-input, and both inverse-image paths. Its higher actions retain the
compatibility paths. back_choice_value uses id_compare_at on the actual
prescribed endpoint witnesses. back_choice_side_fill restricts an actual
side square by applying the parametric action of back_choice_value;
it does not replace that side by a canonical filler.

back_cross_child_at takes the full nine-cell square of compatible
choices and constructs a BackSquareState, using each of the four
prescribed side witnesses. The type does not require the missing
recursive square filler. Required and selected input choices are
expressed by maps whose higher actions give coherent square inputs.
The two A-projection conversion probes are included.

The remaining bridge is to map the contractible BackPickSquare data
into these choices over a fixed A-square, and verify that the induced
observation-square codomain is independent of the choice. Only then can
the fresh recursive clauses be supplied by recursion at that boundary
and the comparison be transported. Productivity must be treated
separately. None of these new declarations has been checked yet.

## Continuation: fixed-A square selections mapped into child states

back_cross_selection.ny implements a direct combined version of the
selection argument, so that the two coordinates are handled together
rather than requiring an additional equivalence between two separately
packed grids. At each cell the A-input is fixed by BackChoiceParam.
BackChoiceFibre is the product of the two outer fibres of the inverse
maps. Contractibility of these fibres follows from eqv_fibre. Iterating
the dependent row construction with contr_bridge and sigma_contr yields
a contractible BackChoiceGrid. Its nine cells map to BackChoice by the
parametric actions of back_choice_from_fibre.

BackCrossA and BackCrossB describe the actual reoriented input square
for back_cross_child_at; back_cross_inverse fixes the A-square induced
by a prescribed B-square. back_cross_selection_child maps compatible
selection data to a full child state with the original side witnesses.
back_cross_selection_required and back_cross_selection_selected use
reflexivity at the prescribed B cells and image choices, respectively.
back_cross_selection_path gives their candidate outer path with the
A-square fixed. The first square-filler component must still be shown
to inhabit a fixed codomain across this path, and the dependent second
component must be transported in its exact family. No recursive filler
or productivity theorem is asserted. The declarations are unexecuted.

## Verified result: arbitrary reverse square

The pinned Narya executable was obtained via the private Actions
reproduction artifact and checked locally against the binary SHA-256
`aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d`.
It reports commit 900e3a04, built 2026-12-03. After explicit import,
argument-order, projection-parenthesis and interior-axis corrections,
all five precursor modules were accepted in a source-only check.
The earlier failure reports and candidate-status statements above are
historical, not the current elaboration status.

The complete reverse square is now defined in back_square_fill.ny:

    fill_back_square : (q : BackSquareState) -> BackSquareType q

It accepts arbitrary compatible four-edge boundaries. Both dependent
components contain all 15 comatch clauses. The two existing-direction
child clauses supply explicit boundary arguments to the higher
applications of the child section. The fresh observation clause selects
compatible B data over the entire fixed A-square and recurses on the
resulting child square. For the comparison, the required grid and the
selected grid live in the same contractible selection type U. The
codomain D of the recursive first component is independent of g : U
by conversion (not an outer eta assumption). Thus the map H(g) given
by that first component carries the selection path to
H(required) = H(selected). fill_back_square_snd_at takes that path as
part of its state and eliminates it before its comatch. Its recursive
clause directly calls itself at the required child state with the
selected first component and the path. No recursive comparison is
wrapped in an outer transport. This follows the method used in
 direct_backward_lift_at, now for the entire square.

Both directional laws, back_first_direction_law and
back_second_direction_law, are accepted with rfl.; they constrain
all projected BackStep fields, including the child section.
The local command

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v back_square_fill.ny

exited 0. These are checker results with no new axioms or holes,
not an independent productivity, positivity, universe-stratification,
or consistency proof. Full dimension-uniform assembly and the internal
Total witnesses for the forward and reverse comparison fibres remain
open. The next mathematical question is whether the two-dimensional
pattern can be made uniform internally without relying on an outer
eta principle; merely repeating higher-dimensional external comatches
is not an internal hereditary inhabitance proof.
