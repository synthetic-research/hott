# Checkpoint XX — internal reverse alignment and path requests

## Status

The exact-head XIX reference run 47546198841 passed 80/80 registered
tests (including expected negative controls). Its downloaded JSON
report records fe489b350c19fb601e4f97a6236a5a57e922cf6d243b33dd2e802f3adf6d6966,
no uncommitted source, and the pinned executable SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The five new modules below were checked locally against the XIX
source bundle, with that exact executable (Narya 900e3a04); each
final source-only check exited 0. All new Git blob hashes match
the checked bytes. The new reference run checks the committed head.

XX internalises the reverse selection over the actual XIX parameter
grid, lifts first-projection factorisation through boundary iteration,
and packages the same-depth first-component path request. It does
not define a full variable-dimensional comatch or a comparison filler.

## 1. Dependent grids over prescribed boundaries

parameter_selection.ny defines param_map_n on ParameterAt (XIX).
ParamLift(n,G,I,J,r,a) lifts the dependent J(s,i) choice family over
an entire fixed compatible I-grid a at a prescribed boundary r.
The successor clause is a dependent pair of endpoint choices and
a bridge of choices over the given mixed I-cell; the endpoint
choices and mixed witness are not independent.

If each J(s,i) is outer-contractible, param_lift_contr proves outer
contractibility of the complete dependent grid by induction on Dim,
using sigma_contr and contr_bridge. This is the parameter-relative
version of XVII's complete-cell selection contraction. In addition:

- param_lift_section lifts a section at fixed I-grid a.
- param_lift_over lifts a section over a given B-grid, mapped to I.
- param_lift_map combines the fixed grid and dependent choices.
- packed_cell_path glues compatible endpoint equalities and an
  equality bridge into an outer path of the whole packed cell.
- param_lift_projection proves that pointwise projection laws hold
  over the full packed grid.
- param_lift_over_map_law and param_lift_section_map_law recover the
  pointwise composed sections at arbitrary depth, including their
  higher actions.

All these statements are internal in n, not scripts generating
separate higher terms for numerals.

## 2. Reverse selection on the exact XIX boundary

fresh_reverse_alignment.ny instantiates ParamLift over BackComplete
and the base interchange_n of XIX. BackFreshA and BackFreshB are
the actual FreshParam types, not a separate CellN representation.
The dependent choice family BackParamPick is the original pair of
inverse-map fibres, with the A-input fixed.

BackFreshPick(n,x,a) is therefore contractible. The required
selection is built over the prescribed B-grid b using reflexivity
paths; the selected selection uses the old e.to / e.fro_to choice.
back_fresh_pick_path joins them at fixed a=back_fresh_inverse(n,x,b).
back_fresh_choice maps such a choice grid to the BackwardFreshInput
grid required by XIX's child transition. The checked projection
and grid laws recover the fixed A-grid, the required B-grid with
its pointwise reflexivity paths, and the selected grid, by outer
equality of complete parameter cells. back_fresh_child_path applies
the original XIX transition to the resulting path of choices.

## 3. Factorisation of full decorated maps at variable depth

parameter_factor.ny introduces dec_apply_n, a direct recursive
forward map from a decorated boundary family at n to the target
boundary family at n. Unlike a general Rep, this forward map does
not introduce a choice of inverse fibre map. dec_step distributes
the parameter grid into the base of the boundary operation and
preserves the original supplied endpoint witnesses.

dec_factor_n proves a general law: if a decorated map followed by
a forward projection factors through a change of parameter at depth
zero, the full composed boundary maps have an outer equality at
every internal depth. The proof inducts on Dim, applying outer.ap
to a transformation of complete FamMap records, using conversion
of the composition and distribution operations. This is not
pointwise function extensionality, or an outer inverse to a codata
projection. The result includes the fibre maps as well as the base
maps, although the alignment below uses the base consequence.

## 4. Fixed-A first observations and recursive requests

fresh_first_factor.ny defines the actual FibrancyFamily with base
Type and fibre isFibrant, and the reverse first projection
backward_first (A, fst). back_child_factor proves by reflexivity
that backward_child_map followed by this projection depends only
on the A input, on the entire complete cell including its supplied
witnesses. back_child_factor_n lifts this factorisation.

Let r(u) = back_direct_child(n,x,a,u), for a fixed A-grid a and a
selection u in BackFreshPick(n,x,a). Let P(s) = back_first_state(n,s).
back_fixed_first(n,x,a) is computed using the A-only map. Combining
dec_factor_n with the packed A-projection law proves

    back_fixed_first_path :
       P(r(u)) = back_fixed_first(n,x,a).

This is an outer equality of the full prescribed first-component
boundary states, not a claimed judgmental equality at variable n.

For a supplied first-component function f : BackFirstFill(n),
back_align_first transports f(r(u)) along that state equality into
the common fixed-A first fibre. back_aligned_first_path applies the
required/selected selection path to this single function of u.
back_unalign_first transports the selected aligned value back to
the required state's first fibre. The inverse-transport round trip
and the aligned path yield

    back_required_first_path :
       f(required_state) = required_first

in that required first fibre. back_fresh_request packages the result
as BackFirstRequest(n,f) with fields state, first, path. It is the
internal counterpart of the data passed to fill_back_square_snd_at
in XVI. It requires a first-component filler function, not a full
comparison filler, and does not transport a recursive comparison
witness. It does transport first observations and use f within
outer.ap; the productivity and conversion behaviour of an eventual
corecursive implementation using these operations must be checked.

## 5. Regression probes and scope

fresh_alignment_probes.ny supplies two rfl. laws at depth two:
the direct decorated evaluator agrees on the entire child base
state with the XIX representation-based evaluator, for arbitrary
compatible BackwardFreshInput grids; and the projected first state
of the new child is judgmentally the fixed-A state, for arbitrary
compatible selections. By XIX's earlier state conversion checks,
the former recovers the XVI historical square child state.

There is no claim of an equality between the direct and
representation-based evaluators at every variable dimension, or
of definitional equality of the chosen outer path proofs. The
fixed-A alignment theorem uses the direct evaluator. In particular,
the required and selected grid laws at variable n are outer
equalities, not a general judgemental conversion assertion.

## 6. Remaining target

XVIII provides the present-direction packages; XIX provides the
fresh local observations and same-depth child transitions; XX
provides the reverse first-observation path request uniformly.
The original comparison filler still requires a dimension-indexed
dependent decomposition of the full comparison boundary fibre
and a genuine assembler that consumes these observations with all
arbitrary prescribed faces. The first-component function supplied
to back_fresh_request must itself be constructed, with appropriate
conversion laws; merely postulating it does not solve that problem.

In particular, do not infer a full filler from the existence of
the individual observation packages or a path between their first
components. XIX's joint Root obstruction remains applicable to
generic outer projection inversion. No independent productivity,
positivity, consistency or stratification result, specialised
higher bisimulation, or universe fibrancy is established. No
language extension is proved necessary.

## Reproduction

From fibrancy/tests, with the exact pinned compiler:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v FILE

for parameter_selection.ny, fresh_reverse_alignment.ny,
parameter_factor.ny, fresh_first_factor.ny, fresh_alignment_probes.ny.
Each final command exited zero. The five modules are registered
in the nonmodal parametric suite. Historical sources and reports
are unchanged.
