# Checkpoint XXXIV — complete forward cube via child-equivalence parameterisation

## Main result

The forward depth-three problem has a checked closed solution in the
refactored comparison presentation:

    forward_cube_fill : FillAt d3 ForwardFamily

where d3 = suc (suc (suc zero)). This fills arbitrary prescribed
boundaries in the original forward family, not only a projected first
component or the image of a newly chosen boundary. The construction is
not a new equivalent criterion. It supplies the full dependent pair,
including all comparison methods. There is no full next-depth filler,
axiom or proof hole in the inputs. Independent productivity and
consistency of this development are not established.

## 1. Computational experiments

Previous exact-head CI run 47622823281 passed all 146 registered
cases, with clean verification commit
53694328e3f7400c7c2a06cdc567c711fe2335550e30314549f77d02928c9ab8.
The complete checked source was extracted from artifact 15976755148;
its tar commit ID matched the report. The pinned executable is
Narya 900e3a04 with SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.

Separating the direct recursive code from the first component did not
solve its normalisation cost. One isolated present method was accepted
in a probe containing holes in the other methods. The complete direct
check was deliberately stopped after 181 seconds, at peak RSS
2,977,088 KiB. Separating the finite assembly from the child functions
checked the first layer but the dependent layer timed out after 150
seconds, peak RSS 2,408,004 KiB. Explicit directional seed parameters
did not help: that process was killed by the 4 GiB container limit
after about 72 seconds (peak RSS 3,693,236 KiB). These are computational
failures, not refutations. The uncompleted probes are excluded.

## 2. The parameterisation

In foundations/transfer.ny, replace the original nominal FibIso
codata declaration with FibIsoWithNext, whose first argument is
N : NextIso. The four local methods are unchanged; its recursive
method uses N.0 for the child-equivalence constructor and retains
N.0 as the constructor in the child comparison. Define the original
FibIso with its unchanged signature as FibIsoWithNext next.
This is a foundational source refactor, not a claimed outer equality
between two separately declared codata types. It keeps every previous
caller name and argument type as specified and requires regression
checking of the existing development.

In comparison/abstract_next_transfer.ny, construct both transfer
and its full comparison with an arbitrary supplied N. The original
local methods are unchanged; the recursive methods use the selected
N.0. These are actual closed functions of N, not axioms or neutral
postulates of witnesses.

The state in abstract_next_family.ny contains N : NextIso along
with A,B,e,Af. Carrying N in the state, rather than as an external
fixed parameter of a family, permits arbitrary bridges of all
the input data, including N. The child map chooses the constructor
from the left fresh endpoint, exactly matching FibIsoWithNext's
recursive field. Both the child state and the full pair of actual
child witnesses are mapped. The two local observation maps ignore
N in their bases and retain the full transport/lift pair and its
dependent comparison proof pair. They use the same ActualFamily
with the earlier unconditional Total construction.

abstract_forward_centre constructs a depth-zero section of this
enlarged family using the parameterised transfer and comparison.
abstract_forward_rep maps an original forward state to the
enlarged state with N=next and the other four fields unchanged.
Its fibre equivalence is literally id_eqv of ForwardFibre, which
checks because the original FibIso is now the specialisation of
the parameterised codata, not a distinct nominal type. The higher
representation and pull_fill_n therefore apply at the original
prescribed boundary. No arbitrary codata eta or forwarding-copy
identification is asserted.

## 3. Complete bridge, square and cube

abstract_bridge.ny constructs both ten-method components at an
arbitrary depth-one boundary from a depth-zero section.
abstract_square.ny constructs both fifteen-method components from a
depth-one section, using the actual higher action of the section
on the swapped boundary for the first direction and on the
original boundary for the second direction.

abstract_cube.ny implements the corresponding twenty-method
components. The fifteen present clauses of each component take
the actual directional methods of the three rotated square seeds,
using the same 312 and 132 permutations as XXXIII. The four
fresh local clauses come from the actual right and left providers;
the first component uses obs, the dependent comparison component
uses wit of the same providers. They are instantiated by
direct_fresh_fill and the unconditional actual_fill_n.
The fresh identity clauses recurse directly on the same child
boundary, constructed from the two independent 27-cell endpoint
grids. The parameterised child equivalence is neutral during
elaboration, avoiding the repeated expansion of the concrete
next implementation. Both full components now check. The initial
complete abstract cube experiment took 49.98 seconds and peak
RSS 1,345,100 KiB, versus the failed direct attempts.

abstract_forward_fill.ny composes the parameterised centre,
bridge, square and cube to give abstract_fill3, with no unproved
lower-depth-section argument. It specialises back by

    pull_fill_n d3 ForwardFamily AbstractForwardFamily
      abstract_forward_rep abstract_fill3

which has exactly type FillAt d3 ForwardFamily. In particular the
actual old boundary is not replaced by an arbitrary new bridge;
the representation supplies a full fibre equivalence on the
specified boundary. This proves full depth-three forward filling
for the refactored presentation, not the all-dimensional forward
criterion or the reverse cube.

## 4. Verification

All six new positive modules and the changed foundational module
were formatted and checked together against the complete actual
XXXIII checked tree with the above pinned compiler. The combined
check completed in 48.56 seconds, peak RSS 1,435,924 KiB, exit
zero, including the closed constant forward_cube_fill. All seven
committed blobs match the locally tested formatted bytes exactly.
The manifest registers 152 cases. The only existing mathematical
source change is the explicit parameterisation in transfer.ny;
no existing name, test expectation or historical report is altered.
The full regression CI on the new head is required before the
foundational refactor can be considered validated across the
existing suite. Temporary alternative probes were not committed.

Reproduce from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v foundations/transfer.ny comparison/abstract_next_transfer.ny comparison/abstract_next_family.ny comparison/abstract_bridge.ny comparison/abstract_square.ny comparison/abstract_cube.ny comparison/abstract_forward_fill.ny

## Next objective

The next constructive problem is the full reverse cube, including
the actual inverse-image alignment for the recursive comparison
field. It is not established that this same parameterisation
suffices there: arbitrary N need not have the concrete next
coherences used in reverse alignment. Then investigate whether
the explicit finite-dimensional pattern can be turned into a
dimension-uniform constructor or an independently verified
observation-depth semantics. The present result is finite-depth;
it does not establish ComparisonDiagonalLifts, full higher
bisimulation, universe fibrancy, independent positivity,
productivity, normalisation, stratification or consistency.

PR #6 remains a draft and unmerged.
