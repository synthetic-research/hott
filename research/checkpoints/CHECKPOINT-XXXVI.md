# Checkpoint XXXVI — internal successor (work in progress)

## Target

Construct closed internal functions

    (n : Dim) → FillAt n ForwardFamily → FillAt (suc. n) ForwardFamily
    (n : Dim) → FillAt n BackwardFamily → FillAt (suc. n) BackwardFamily

or a stronger inductive invariant with a closed base and a preserving
successor. The existing zero-depth sections and induction on Dim would
give ComparisonFillers; fib_bisim_from_fillers then gives FibBisimulation.
The weaker ComparisonDiagonalLifts route remains admissible.

No generic successor for arbitrary Family is asserted: the weak_total_square
obstruction from XXXI remains in force. No external enumeration of higher
comatches counts as an internal successor.

## XXXVI-A: reverse fixed-source alignment (candidate, not yet checked)

The original-family fresh_first_factor.ny already proves variable-depth
factorisation of the reverse first projection. XXXV uses a different,
NextIso-parameterised family and direct interchange/evaluation.
The new comparison/abstract_back_alignment.ny ports that argument to
AbstractBackwardFamily and the actual AbstractBackGridBase.

The proposed zero-depth factorisation is a whole FamMap equality:
the child followed by its first projection factors through the A-input
alone, including the fibre map, not just the carrier type. The proposed
abstract_back_child_factor_n uses dec_factor_n and the complete grid
projection uses param_lift_projection. Combining these gives
abstract_back_fixed_first_path, an outer equality of complete projected
boundary states at variable n, not a judgmental equality.

A supplied first-component section at the *same* dimension can then be
aligned to the fixed-A first fibre, compared along the existing
abstract_back_grid_path and unaligned into the required child. The
resulting AbstractBackFirstRequest retains the required state, chosen
first witness and outer equality from the canonical first witness.
Only first-component observations are reindexed, never a recursively
produced comparison code. abstract_back_grid_required_law is intended
to identify the required choice with the actual B grid, including the
reflexivity inverse-image paths.

AbstractBackwardSplit uses the existing dep_over_n to retain the exact
dependent code over the projected first component, and abstract_back_pack
reassembles the full fibre with a first-projection path. This is a
candidate interface for the uniform dependent comparison recursion.

## Remaining mathematical work

1. Construct the first component at successor depth without assuming
   a same-depth section or enumerating native directional methods.
2. Connect the fresh request and the actual native identity method,
   preserving all existing directional methods and prescribed faces.
   The candidate alignment only supplies the request, not this recursion.
3. Construct the dependent code at that exact first witness, uniformly
   for the reverse family, and the analogous forward assembly.
4. Prove the specialised successor or stronger inductive invariant,
   pull it back to the original families, and derive the closed results.

The current candidate is not a new complete filler, an arbitrary-depth
successor or an obstruction. The native higher-method assembly is still
the central open problem.

## Verification status

XXXV's prior CI passed 159/159 cases (run 47625996580).
The new source is registered as an expected-accept case (160 cases).
It was adapted from the existing checked argument by source inspection;
the pinned Narya executable was not available in the authoring runtime.
Typechecking and canonical layout for this candidate remain unverified
until exact-head CI. No new axiom, admitted hole, changed expectation,
or claim of a checked proof is made. Do not merge pending verification.

Independent positivity, productivity, termination, normalisation,
universe stratification, consistency and universe fibrancy remain open.

## XXXVI-A continuation — renamed source and dependent request consumer

The initial candidate's exact-head verification (47627348725) failed:
159/160 files met their expectations. The downloaded verification report
(artifact 15978597693) reports E0300, unbound id_eqv, at the dependent
split. The subsequent naming/layout refactor renamed the module to
comparison/abstract_backward_alignment.ny and id_eqv's defining module
to comparison/backward_specs.ny. Add that explicit import rather than
changing the equivalence or weakening a test. The refactor's own run
47631036915 had already failed layout because the parametric sources
were not accepted; its check was still running when this continuation
was prepared. No inference is made about the rest of that run.

The new candidate declarations make the remaining recursive interface
explicit:

- abstract_backward_actual_child evaluates the original B-input grid
  directly, using the required pointwise choices. Its outer state
  equality to abstract_backward_required_child follows by applying the
  direct boundary evaluator to abstract_backward_grid_required_law.
- AbstractBackwardCodeFill is a dependent code section at a supplied
  canonical first section. abstract_backward_code_at eliminates the
  prescribed first-component equality before invoking that section.
- abstract_backward_fresh_aligned_code consumes the complete prescribed
  first request; abstract_backward_fresh_aligned_fill packs its result
  into the required child fibre, with an outer first-projection law.

These are conditional same-dimension operations. In particular the
code section is an explicit input, not produced from a lower-depth
section. Path elimination is ordinary outer equality elimination, not
evidence that the eventual corecursive call is guarded. The whole
required state equality is outer, not judgmental. No transport of
a newly constructed full successor, unproved inverse to the joint
projection, or extra axiom is introduced.

The decisive next obligation is unchanged: construct first and code
sections at successor depth using native higher observations, without
supplying those same-depth sections as hypotheses. The checked
joint_projection_obstruction rules out a generic inverse to joint
ordinary observations; a specialised construction must retain the
fresh observation as well. The new request consumer is not that
construction. No new test registration is needed because the renamed
alignment module is already expected-accept. Typechecking/layout of
the continuation still require exact-head CI; no local pinned
executable was available. PR stays draft.

## XXXVI-B — direct present-axis seeds (candidate)

Run 47631446008 verified 160/160 expected outcomes using pinned Narya
900e3a04, including the renamed alignment module and dependent request
consumer. The lint job found only four layout hunks in that module;
the exact reported layout changes are applied here. XXXVI-A's
mathematical declarations are therefore checked at the preceding head
c0447f51; no changed proof term is needed for that formatting repair.

The previous rotated projections supply an ordinary observation
package by choosing new projected values. The finite bridge, square
and cube comatches instead use the actual higher action of the
previous-depth section at each present direction. To express that
specific strategy internally, boundary/present_axis_seeds.ny proposes
a direct reversible axis selection, indexed by n and k. For k=0 the
outermost axis is selected; k=1,...,n moves the corresponding inner
axis to the outside while retaining the order of the other axes.
Greater k saturates. Both directions act on the entire prescribed
base and fibre; the two whole-map outer roundtrip laws are proposed
by induction. The cube probes recover the finite middle and inner
adjacent swaps.

For a successor boundary q, the selected outermost base cell x
retains the other prescribed faces. Its complete seed is

    (f (x.lo), (f (x.hi), rel f (x.mid)))

for f : FillAt n G. Direct interchange moves that complete axis
inside the remaining n boundary axes. Applying map_n to the actual
observation map evaluates the seed in the exact projected fibre.
Alternatively applying dec_apply_n with the whole supplied parameter
grid evaluates the actual child map. The same observation types admit
projections of an actual successor witness if one is independently
available; such a witness is not an input of the seed construction.

comparison/abstract_present_seeds.ny specialises this to both
parameterised comparison families. For each chosen present axis,
one obtains the two linked local pairs and the identity-child
function from only f. The forward bridge probes compare the seed
with the ordinary native right and identity observations of the
checked finite bridge, by conversion.

This supplies the *present* data, not an interpreter turning an
internal index into a native codata method label. In particular the
projected base does not retain the two selected-axis endpoint values
as constraints on these ordinary observations; they must still be
respected by the fresh method and the full successor witness.
Neither the joint ordinary observation projection nor a mere tuple
of seeds has been proved to admit a reconstruction preserving all
higher actions. The existing joint_projection_obstruction prevents
asserting such a generic inverse. The remaining task is a specialised
assembly of all present and fresh methods, including the recursive
child and dependent alignment, at variable dimension.

Both new modules are expected-accept candidates registered for CI.
Their local typechecking and canonical layout are unverified because
the pinned compiler is unavailable here. No axioms or weakened
expectations, no finite dimension-four filler, no arbitrary-depth
successor, and no productivity claim. The PR stays draft.
