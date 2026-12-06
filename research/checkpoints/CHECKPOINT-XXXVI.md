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
