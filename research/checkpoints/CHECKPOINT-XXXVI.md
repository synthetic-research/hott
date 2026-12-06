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

## XXXVI-C — unital endpoint replacement as a stronger induction invariant (candidate)

XXXVI-B's mathematical declarations passed 162/162 expected outcomes at
311e0bc2, pinned Narya 900e3a04 (run 47632006631). Layout failed on the two
new modules. The visible formatter hunks are applied in this commit; the
verifier truncated the first diff, so remaining layout differences may
persist. No proof change is made to those two modules.

The obstacle in the earlier endpoint replacement tower is exact: the
transverse faces are self-replacements, not necessarily the actual supplied
faces. Rather than trying to reify an internal index as a native method
name, strengthen the replacement operation with a proof-relevant unit:

    replace(r,w,a,b) : F[r.s2](a,b)
    unit(r,w) : eq (F[r.s2](r.z0,r.z1))
                    (replace(r,w,r.z0,r.z1)) w

The unit is outer equality of the COMPLETE witness, not observational
equality, projected equality, judgmental eta or an inner bridge. Its
actual higher action is therefore also available.

The proposed boundary/unital_replacement.ny supplies a generic successor
on this stronger structure. Swap the two axes, apply the higher action
of replace with both new endpoint bridges, and use tr2 with the two unit
paths to restore the prescribed transverse faces. Swap back. The result
has exactly the original mathematical base bridge and the independently
prescribed new endpoints. To close the induction, apply graph_bridge to
the actual higher action of unit: it identifies the corrected self-patch
with the original complete interior witness. This produces the unit at
the next depth, not merely a replacement operation. Ordinary internal Dim
recursion then supplies unital_at_n and successor_from_unital. A
depth-zero section supplies an actual seed along the prescribed bridge.

comparison/unital_successor.ny specialises this reduction to the existing
forward_replace and backward_replace. The only new hypotheses are their
outer self-replacement laws, ForwardReplacementUnit and
BackwardReplacementUnit. Neither is claimed to be inhabited. If both are
proved (or other unital operations constructed), the candidate implication
gives ComparisonFillers and ComparisonBisimulation via the existing
theorems, without an all-dimensional native comatch. This is a sufficient
route, not a claimed equivalence: it may be too strong even for comparison
fibres. In particular, the existing observational self-cancellation
results do not prove these outer equalities.

obstructions/unital_replacement_obstruction.ny uses the earlier weak
square counterexample to test the strengthened criterion: a unital
replacement on that family would produce its impossible depth-two
filler. So the unit cannot be added as a free generic coherence, even
allowing an entirely different replacement algorithm.

All three modules are new expected-accept candidates; 165 registered
cases. Pinned Narya remains unavailable locally. The core induction step,
its unit law, the specialisations and the obstruction must be checked
by exact-head CI. If accepted, the research priority becomes proving
or refuting the two specialised outer unit laws, rather than further
enumerating higher methods. If the criterion fails for the actual
comparison families, retain XXXVI-A/B and investigate the weaker
one-sided-lift or native-assembly route. No arbitrary-depth comparison
filler or independent productivity, normalisation or consistency
theorem is claimed.

## XXXVI-D — local fresh self-replacement unit (candidate)

Run 47632723751 passed 165/165 expected outcomes, pinned Narya
900e3a04, including unital_boundary, unital_at_n, successor_from_unital,
the comparison reduction and the weak-family unital obstruction.
Thus XXXVI-C is checked at 1090f558. The remaining condition is a
full outer self-replacement law for the actual comparison fibres.
The lint job identified layout differences in three files. This
commit applies the complete visible formatter hunks; two reports
were truncated, so further formatting may be necessary.

The checked self_cancellation.ny gives recursive ComparisonObsEq
between a common-source/common-target self-cancellation and the
identity comparison. This is not outer equality of either code or
fibrancy witness. Nevertheless its actual higher action can be used
at arbitrary related inputs, rather than only at degenerate ones.

The new candidate replacement_fresh_unit.ny first proves two local
lemmas by path elimination: replace_pair_endpoints (or its reversed
version) returns the original complete related pair if the two
endpoint cancellation PairCodes equal the reflexive pair. This
is equality of the whole dependent pair, not separately asserted
transport and lift equalities, and needs no UIP or funext.

It then tests this property on the actual self-replacement first
components, not a substitute algorithm. The four probes take an
arbitrary bridge q of ForwardBoundary or BackwardBoundary, actual
related witnesses w, and arbitrary inputs on the appropriate
side. The fresh native right and left methods of the higher action
of forward_replace_first/backward_replace_first, with original
endpoints, are compared with the original witness's fresh methods.
After sym the fresh direction is the first ordinary projection.
The proof uses the actual higher action of common_source_self_obs
or common_target_self_obs at the two endpoints, and the paired
self-patch lemma. This is a candidate for exact nondegenerate local
unit coherence; it is not the full unit.

If accepted, the four local observations of the first component
are no longer the missing part of the self-patch equality at this
depth. Recursive child observations, the dependent comparison
component, and the upgrade to a single outer equality of native
codata remain distinct obligations. In particular even a complete
recursive observational equality would not by itself give the
outer unit required in XXXVI-C. Do not infer a refutation from an
elaboration failure or a rejected rfl probe. A proof or explicit
counterexample for the specialised unit is still required.

One new expected-accept module (166 cases). The pinned executable
is unavailable locally; the candidate must pass exact-head CI.
No new axiom, hole, changed expected outcome, finite higher filler,
or claim of an unconditional comparison successor.

## XXXVI-E — isolate outer unit from cancellation and native forwarding (candidate)

XXXVI-D's lint job (47633259338) reports that Narya did not accept
the parametric suite. At preparation time its individual check job
was still running and its verification artifact was not available.
The failed candidate is retained with its expected-accept registration;
do not interpret this as a mathematical counterexample, and do not
weaken the expectation. Diagnose the exact declaration once the
individual report is available.

The new independent module comparison/outer_unit_reduction.ny
separates the two possible failures of the first-component unit.
For arbitrary native fibrancy bridge w, define identity_patch
and identity_patch_reversed by applying the actual replacement
algorithms with both endpoint comparison codes comparison_refl.
The two reduction lemmas eliminate *outer* paths of the input
cancellation codes, reducing a self-patch to that identity patch.
They do not claim that pointwise paths of local observations can
be eliminated as paths of the codes.

IdentityCodeOuterUnit is a restricted extensionality hypothesis:
only a comparison with the identity code, over a fixed identity
equivalence and a fixed fibrancy witness, is involved. Under this
hypothesis the checked common_source_self_obs/common_target_self_obs
supply the required outer paths for the actual cancellation codes.
The separate IdentityPatchUnit and IdentityPatchUnitReversed
hypotheses state outer unit of the complete native bridge with the
identity cancellation codes. These are not the rejected judgmental
eta law, and are not established merely by the cancellation reduction.

The forward_first_unit_reduce and backward_first_unit_reduce
candidates combine these two steps. The converse necessary condition
(first projection of the full unit) is explicit. The dependent code
unit is indexed by the actual first path, using eqd; a generic pair
path elimination then reconstructs the full specialised unit. No
choice of a different first witness or unproved equality of codes
across different first values is used.

This is a diagnostic sufficient reduction, not a proof of the
extensionality or identity-patch hypotheses and not evidence that
they are necessary individually. It is also independent of the
unverified fresh local probes. The next decision should be whether
a propositional native forwarding law is available in the current
nonmodal fragment or whether the unital route is too strong.
The dimension-uniform successor from XXXVI-C remains checked and
conditional. New module expected-accept (167 registered cases);
local pinned compiler unavailable. No new axiom, proof hole, or
changed test expectation.

## XXXVI-F — one-sided unit reduction and verification feedback (candidate)

The XXXVI-D check was cancelled on the next push. Run 47633757260
at fe191965 had a failed layout job and an in-progress individual
check when preparing this commit. The check falls back to checking
each accepted file separately when a batch fails, while CI buffered
all output until completion. The formatter discarded the actual
compiler diagnostics. The last verified mathematical result is
XXXVI-C at 1090f558 (165/165). D/E are not established.

This commit adds a small generic proof candidate directly to the
already registered boundary/unital_replacement.ny. A source patch
and a target patch each preserve the other endpoint exactly and
have their own outer unit. Their sequential composition gives
the two-sided unit: at unchanged endpoints, apply congruence of
the target self-patch to the source unit, then concatenate with
the target unit. Conversely restricting the original operation
gives both one-sided units. This is mutual derivability, not a
claim of equivalence of the operation types or a strictly weaker
combined condition. The existing internal successor can therefore
be used from two specialised one-sided units if they are proved.
No new specialised unit or successor is asserted.

The verifier now prints batch error diagnostics before its existing
per-file fallback and prints the actual formatter compiler errors
on failure (or a bounded raw output tail if there are no parsed
errors). CI streams check output through tee with pipefail and
keeps the existing summary and exit status. No accepted/rejected
test, scan, compiler pin, timeout, fallback, or success criterion
is changed. This is a diagnostics-only infrastructure change to
make the two rejected candidates repairable. The existing replay
rule still applies to the verifier change. The new push supersedes
the older PR check by the existing concurrency policy; it should
not be superseded in turn before its first error has been recovered.
Pinned Narya is unavailable in the authoring runtime (upstream
download inaccessible), so the new one-sided declarations and
all outstanding candidates still require CI. No manifest change.

## XXXVI-G — repair the reported outer-unit elaboration failures

The diagnostic improvement in XXXVI-F worked. Run 47634856638,
layout job 146035563795, reports seven errors, all in
comparison/outer_unit_reduction.ny, before the full per-file
check completes. They are E0401 at the two identity-patch
reductions (matching does not substitute the fixed left
endpoint), E1200 at unit_pair_path (eqd not exposed as a
datatype at the projected pair arguments), and two E0401
reports for each specialised full-unit assembly (Pair^p is
not definitionally Pair). These are actual compiler errors,
not evidence against any outer unit hypothesis.

Repair the two identity-patch reductions by two ordinary
congruences and concatenation, with the same equality hypotheses
and conclusion. Replace the duplicate pair equality proof by
the existing checked pair_decode from hereditary_inhabitance.
At each specialised full-unit assembly construct an ordinary
dependent pair from the native first/code projections; apply
pair_decode there and outer.ap of the explicit native packing
map. The original full native equality remains the result.
No outer eta for codata is introduced; the pack is the actual
record constructor, not a decoder of projected native methods.

The two generic paired self-patch lemmas in
replacement_fresh_unit.ny use the same left-endpoint pattern
as the reported reductions, so proactively replace them by
congruence and concatenation as well. The final reflexive-code
patch reduces to the original related pair by the existing
definition. The four nondegenerate specialised probes remain
unchanged. The formatter stopped at outer_unit_reduction;
absence of further diagnostics does not certify those probes
or the new one-sided declarations.

The new commit leaves every expected outcome and the compiler
pin unchanged. It supersedes the diagnostic run after extracting
its first errors. Exact-head CI remains necessary, including
canonical layout and the verifier replay. No new mathematical
hypothesis, specialised unit, or all-dimensional comparison
filler is claimed.

## XXXVI-H — checked coherence baseline; canonical layout

Exact-head run 47635212688 at 35d2c369 passed the mathematical
check: 167/167 expected outcomes at pinned Narya 900e3a04.
In particular boundary/unital_replacement.ny (including XXXVI-F),
comparison/outer_unit_reduction.ny and
comparison/replacement_fresh_unit.ny all passed. The verifier
change also passed 49/49 archived replay cases on
checkpoint-xv-import. The verification_check artifact is
15981527981, checked-source 15981557790, and verification_replay
15982125096. The formatter accepted all 158 expected-accept
sources and reported canonical layout differences in four files
only. This is not a failed proof check.

Consequently the following are now checked, not merely candidates:
the four nondegenerate fresh local transport/lift pair units of
the actual replacement first components (XXXVI-D); the conditional
outer-unit decomposition using ordinary congruence, explicit native
packing, and the actual first-component path (XXXVI-E/G); and the
one-sided/two-sided unit reductions (XXXVI-F). The specialised
outer identity-code extensionality, native identity-patch forwarding
and dependent code-unit hypotheses remain uninhabited here.
No unconditional comparison successor follows from the new lemmas.

Apply every complete, visible canonical-format hunk from lint job
146036738966, checking that the four Narya files differ only by
whitespace. The diagnostics truncated three files' remaining diffs
(19, 210 and 256 additional lines in the original output); those
are not guessed. Increase the per-file displayed diff limit from
40 to 500 lines so the next run can expose the remaining layout
changes in full. This affects diagnostic verbosity only, not
compiler inputs or any acceptance criterion. No theorem terms,
manifest entries, compiler pin, or CI workflow changed.

This iteration consolidates the checked mathematics rather than
adding another speculative interface. Exact-head formatting/check
and archived replay still need to pass at the new commit. The next
mathematical experiment should target a native outer-unit witness
or a counterexample, not another conditional reduction: the local
pair equalities do not establish a recursive child equality or
outer extensionality. A weaker diagonal-lift construction remains
a legitimate alternative if the outer unit is too strong.

## XXXVI-I — direct native identity-patch computation (candidate)

Run 47635710273 at 56be438b again checked 167/167 expected
outcomes at pinned Narya 900e3a04 and 49/49 archived replay
cases. Only canonical layout in three files failed. All complete
formatter hunks are applied here by line position, checking the
entire resulting file differs only by whitespace (the diff can
move repeated lines between hunks).

The next experiment concerns the actual native identity patch
from XXXVI-E, independently of comparison-family cancellation.
In comparison/native_identity_patch.ny the boundary contains
two types, their exact mathematical bridge and both fibrancy
endpoints. The fibre is the complete native bridge. Both patch
functions are the existing identity-code instances, not new
replacement algorithms.

For each orientation, the present complete transport/lift pairs
and ordinary child are proposed to reduce to the original.
The fresh complete pairs at an arbitrary nondegenerate higher
action are proposed to be judgmentally unchanged. The fresh
child computation is tested by conversion against the same
patch operation at the actual fresh child, with both prescribed
endpoint child fibrancies. This isolates the remaining recursive
obligation rather than asserting equality of the child from
its projections.

A separate negative conversion probe asks for rfl at the full
native identity-patch outer unit with arbitrary boundary and
witness. Its predicted rejection is registered with a specific
error and markers, not a general expected failure. If accepted,
inspect the actual proof and reconsider the expectation; if
rejected this does NOT refute propositional outer equality.
The positive module is independent of this negative probe.
169 cases total. All probes need exact-head CI; the pinned
compiler is unavailable locally. No new extensionality
hypothesis, changed existing expectation, or all-dimensional
comparison filler is claimed.

## XXXVI conclusion — verified conditional reduction

Run 47636581171 at 24e9ebfc checked 169/169 expected outcomes
on pinned Narya 900e3a04 and reproduced 49/49 archived cases.
The positive native identity-patch module and the specific
negative conversion probe both passed their expectations.
The report is artifact 15982700952; archived replay 15982701210.
Only the new module's layout failed; all reported hunks are
applied in the following commit, with a whitespace-only check.

The checked theorem is conditional on ForwardReplacementUnit
and BackwardReplacementUnit for the EXISTING algorithms.
comparison_fillers_from_units and comparison_bisim_from_units
consume these as ordinary parameters. No axiom is declared.
This is an internal dimension-uniform result, not a family of
externally generated comatches. It does not establish the
hypotheses. AllFillers, the diagonal lift criterion and
ComparisonBisimulation are mutually derivable in the checked
development; this equivalence is not a necessity proof for the
particular replacement unit. The generic unital obstruction
rules out an unrestricted generic successor from the weaker
lower-dimensional hypotheses, not a specialised solution.

The local unit computations and exact recursive fresh-child
computation pass, but the full native identity-patch reflexivity
probe is rejected. No proof of propositional nonderivability is
available. We stop enumerating higher dimensions. XXXVI is
closed as a conditional reduction; XXXVII investigates the
semantic and metatheoretic strength of its assumptions.
