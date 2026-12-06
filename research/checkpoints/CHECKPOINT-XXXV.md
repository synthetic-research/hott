# Checkpoint XXXV — complete reverse cube with fixed-source alignment

## Main result

The reverse depth-three construction checks in full:

    backward_cube_fill : FillAt back_d3 BackwardFamily

where back_d3 is suc (suc (suc zero)). This fills an arbitrary
prescribed boundary of the actual reverse comparison family, not
only its first projection or a boundary in the image of a patch
map. Both full comparison families now have checked closed
fillers through depth three. The reverse cube uses XXXIV's
parameterisation of FibIso without further changes to the
foundational definition. No additional coherence axiom on NextIso
is needed.

## 1. Parameterised reverse transfer and local observations

comparison/abstract_back_transfer.ny defines next_at_with by outer
path induction on the two paths from the inverse images to the
prescribed A inputs. In the reflexive case it evaluates the supplied
N : NextIso. back_transfer_with uses this operation in the recursive
identity method and the existing pull_right and pull_left for the
local methods. back_compare_with_at generalises the first witness
by an outer equality from the constructed transfer to that witness.
The identity method obtains a path of first witnesses by contracting
the two complete inverse fibres, with the source inputs fixed.
The recursive call consumes this path instead of transporting a
recursively constructed comparison. back_compare_with specialises
the path to reflexivity. These functions check for arbitrary N.

comparison/abstract_back_family.ny includes N in AbstractBackwardState,
together with A, B, e and Bf. Its fibre is the dependent pair of a
source fibrancy witness and its full FibIsoWithNext comparison.
abstract_backward_centre supplies the section at depth zero.
abstract_backward_rep takes the original reverse state to the
enlarged state with N=next; the fibre equivalence is id_eqv of the
original BackFibre. It does not require a new nominal codata
identification.

The right and left observation maps have the same original local
specifications, since the four local comparison methods are
independent of N. The fibre maps retain both the actual transport/
lift pair and the complete dependent comparison proof pair.

## 2. The child state and its complete inverse-input grid

At a complete state cell x, AbstractBackA and AbstractBackB are the
two independent source and target inputs at its fresh endpoints.
AbstractBackPick(x,a) is the product of the complete inverse fibres
of the two endpoint equivalences over the prescribed A inputs a.
The required selection for b consists of b and the reflexivity
paths; the selected choice for a consists of its images under e.to
and the paths e.fro_to. abstract_back_pick_contr proves
contractibility of the complete dependent choice.

AbstractBackChoice retains a and the entire choice in its fibre.
The child state uses N from the left fresh endpoint, the prescribed
A inputs, the chosen B inputs, next_at_with and the actual child of
Bf. Its fibre map retains the actual child first witness and obtains
the actual child comparison by eliminating the two supplied outer
paths in abstract_back_child_code_at. For reflexive paths this is
the original relative identity method itself. There is no assumed
natural equivalence between different N implementations.

comparison/abstract_back_grid.ny works over the direct interchange
of XXXIII, with the complete higher cells retained. It computes the
whole inverse A grid from a supplied B grid. The required and
selected inverse choices are ParamLift grids over that same A grid.
param_lift_contr proves their contractibility at arbitrary internal
dimension; abstract_back_grid_path compares required to selected
via the centre. The complete child boundary is constructed by
param_lift_map and direct_fresh_param_boundary using the actual
child map. These operations retain the paths and all higher
parameters, not merely a collection of vertexwise selections.

## 3. Full recursive reverse bridge, square and cube

The three finite-dimensional assembly modules use the same rotated
higher actions of lower-dimensional sections as XXXIV. Both
components take their present methods from the same directional
seed. The four fresh local methods are obtained from the linked
obs and wit fields of the same ActualFamily providers, instantiated
by the unconditional actual_fill_n. The first component's fresh
identity method recurses at the selected child of the actual A grid.

For the dependent comparison identity method, form the required
child r at the actual B grid k, with a its inverse A grid. Let U be
the complete fixed-a inverse choice grid, u its required value and
w its selected value. At each of depths one, two and three the
function H from U to the first-component type at r is well typed:
the entire first-component type of the child depends on a, not on
the choice in U. In these fixed-dimensional constructions that
conversion is checked directly, without transport of a first
witness between different first-component types. Applying outer.ap
to H and the grid path u=w gives the required equality H(u)=H(w).
The recursive code_at consumes r, H(w) and this equality. Its
outer path match is performed before constructing the comparison
methods. Thus the actual B inputs and the selected first witness
are both retained, and no recursively produced comparison is
transported after its construction.

The depth-three case checks all twenty methods in each component,
with three present directions and five fresh methods. The
lower-dimensional sections are constructed in abstract_backward_fill.ny
from the parameterised centre, bridge and square; no additional
section hypothesis is required for the closed result. Applying

    pull_fill_n back_d3 BackwardFamily AbstractBackwardFamily
      abstract_backward_rep abstract_back_fill3

produces backward_cube_fill at the exact original arbitrary reverse
boundary. This is a genuine new full filler, not just a reformulation
of a criterion. It is a finite-dimensional construction, not an
internal induction defining fillers for all dimensions.

## 4. Verification

XXXIV regression CI run 47624537212 succeeded, with all 152
registered cases passing. The downloaded report (15977435786)
records clean verification commit
22eaef8635ead7b11019a1ebcf0b16ee1f270d535b067c1f107c2f2fd321f157.
The exact checked source tree was extracted from checked-source
artifact 15976639636 and its tar commit ID matched the report.
Narya 900e3a04 executable SHA-256:
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.

The parameterised depth-zero, grid and bridge modules checked,
and the complete square check took 9.13 seconds (182,012 KiB
peak RSS). The initial cube adaptation retained B rather than A
in one first-component type and was rejected. Correcting that
source/target field gave a full reverse cube and closed
specialisation check in 47.86 seconds (1,593,748 KiB peak RSS).
All seven new modules were formatted and then checked together
against the exact current source tree, in 40.88 seconds with
1,623,668 KiB peak RSS, exit zero. All seven committed Git blob
hashes match the tested formatted source bytes. No reconstruction
of dependencies was used. The manifest now registers 159 cases
and exact-head CI is required to confirm the new integration.

No existing mathematical source, name, historical report or test
expectation is changed. No new axiom or proof hole is introduced.

Reproduce from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison/abstract_back_transfer.ny comparison/abstract_back_family.ny comparison/abstract_back_grid.ny comparison/abstract_back_bridge.ny comparison/abstract_back_square.ny comparison/abstract_back_cube.ny comparison/abstract_backward_fill.ny

## Next objective

The verified constructions at dimensions one, two and three share
a method-by-method pattern. Rather than indefinitely accumulating
separate finite-dimensional fillers, seek an internal
dimension-uniform interpretation of the directional methods and
the fresh recursive method, with the reverse fixed-source alignment
at variable depth. The main issue is to relate the internal
dimension to the native higher codata observation signature without
assuming the desired successor. A generator of further finite
comatches is evidence for a schema, not an internal theorem about
all dimensions.

The complete arbitrary-dimensional fillers, ComparisonDiagonalLifts,
higher bisimulation, universe fibrancy and independent positivity,
productivity, termination, normalisation, universe stratification
and consistency remain open. PR #6 remains unmerged.
