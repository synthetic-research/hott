# Higher fibrancy: mathematical development

## Principal argument and open construction

For an equivalence e : Eqv A B, the goal is the specialised higher
bisimulation between isFibrant A and isFibrant B with relation
FibrancyComparison A B e.
The checked current criterion is mutual derivability, not an unconditional proof:

    diagonal_comparison_bisim : ComparisonDiagonalLifts -> ComparisonBisimulation
    diagonal_comparison_from_bisim : ComparisonBisimulation -> ComparisonDiagonalLifts

For either comparison family G, let S_n and F_n be the base and fibre of
boundary_n(n,G). For every internal dimension n, arbitrary base bridge
p : Br S_n s0 s1 and prescribed a : F_n(s0), the right operation returns
a pair (b : F_n(s1), w : rel F_n p a b); the left operation is dual.
The opposite witness is chosen, but every supplied face is retained.
The still-open obligation is to construct these operations uniformly.
Do not use the conditional lifts_from_two_depths as a circular induction.

### Reading path

1. [Outer equality and equivalence](foundations/outer_fragment.ny),
   [bridge equivalence](foundations/bridge_equivalence.ny), and
   [fibrancy and comparison](foundations/fibrancy_transfer.ny).
2. [Hereditary inhabitance](boundary/hereditary_inhabitance.ny),
   [inner contraction](foundations/inner_contraction.ny),
   [full fibre criterion](comparison/inner_criterion.ny), and
   [hereditary criterion](comparison/hereditary_criterion.ny).
3. [Boundary tower](boundary/boundary_tower.ny) and
   [comparison tower](comparison/comparison_tower.ny): arbitrary prescribed
   relative fibres are represented at successor dimension, with dimension
   bridges handled by constructor induction.
4. [Fixed-signature interpreter](boundary/closed_lift_presentation.ny):
   right.p, left.p, next.p yield isFibrant through five fixed clauses,
   carrying the full relative representation in the recursive state.
5. [Tower lifts](comparison/tower_lifts.ny) and
   [diagonal lifts](comparison/diagonal_lifts.ny): common-index one-sided
   lift operations suffice for the original specialised higher bisimulation,
   and the converse follows via the all-dimensional fillers.

This is a conceptual reading path. The exact transitive imports are recorded
in [DEPENDENCIES.md](DEPENDENCIES.md); the closure has 35 modules including
the entry point, of which eight were introduced in PR #3. Reachability does
not establish logical minimality.

## Subject-based layout

| Directory | Content | Modules |
| --- | --- | ---: |
| [foundations](foundations/) | Equality, equivalence, contractions, fibrancy and transfer infrastructure | 7 |
| [boundary](boundary/) | General relative-boundary, dependent section, selection, representation and closed-presentation constructions | 36 |
| [comparison](comparison/) | Specialised comparison theory, criteria and alternative uniform assembly constructions | 66 |
| [examples](examples/) | Concrete directional, square and lift-interpreter constructions, with their supporting definitions | 9 |
| [obstructions](obstructions/) | Proven nonmodal reconstruction, section-lifting, relative-transport and successor obstructions | 5 |
| [tests](tests/) | Positive conversion regressions and expected compiler rejections | 17 |

These are subjects, not enforced architectural layers: imports follow actual
mathematical dependencies. An alternative construction is not an unsuccessful
experiment merely because it lies outside the current principal import closure.
All 160 fibrancy source cases are registered for verification; none was discarded.

## Supporting results

- [Forward square](examples/forward_square_fill.ny) and
  [backward square](examples/backward_square_fill.ny): arbitrary compatible
  prescribed faces, both complete components and directional conversion laws.
- [Uniform selection](boundary/uniform_selection.ny) and
  [backward selection](comparison/backward_selection_uniform.ny): full compatible
  inverse-image choice grids with contraction.
- [Observation families](comparison/observation_families.ny),
  [fresh nonrecursive observations](comparison/fresh_local_uniform.ny),
  [fresh child transitions](comparison/fresh_child_uniform.ny), and
  [backward alignment](comparison/fresh_first_factor.ny): internal constructions
  supporting an alternative assembler, not joint realisation or full filling.
- [Dependent decomposition](comparison/comparison_decomposition.ny) and
  [prescribed comparisons](comparison/prescribed_comparisons.ny): full
  comparison fibres are equivalent to dependent pairs over their first
  observations; the backward path-aware comparison interface is conditional.
- [Root obstruction](obstructions/root_eta.ny) and
  [joint projection obstruction](obstructions/joint_projection_obstruction.ny): no generic
  outer left inverse to the specified forgetful projection; not refutations
  of the observation η laws. [Method forwarding control](tests/negative_fibrancy_eta.ny)
  rejects judgmental eta, not propositional eta.

- [One-sided section lifting](boundary/section_lifts.ny) and
  [forward observation lifting](comparison/forward_observation_lifts.ny): a constructive
  restricted extension at arbitrary internal dimension, using the prescribed
  source section and contractible related-input slices. Only the already
  unconditional compatible-section packages use next-dimension fillers;
  comparison lifts are supplied at the same dimension. The full comparison bridge is still open.
- [Section-lift obstruction](obstructions/section_lift_obstruction.ny):
  pointwise two-way lifts and a pointwise section do not imply even a
  right lift of ordinary or split sections along arbitrary input relations.
  This does not refute the specialised comparison lifting problem.

- [Fibrant slices](boundary/fibrant_slices.ny),
  [dependent sums](boundary/fibrant_sigma.ny) and
  [dependent functions](boundary/fibrant_pi.ny): hereditary inhabitance
  of the complete related-input slices, and full fixed-signature
  fibrancy constructions for dependent sums and functions.
- [Observation inputs](comparison/observation_input_fibrancy.ny) and
  [choice coherence](boundary/section_coherence.ny): the forward
  packed inputs are fibrant at every dimension, and ordinary same-dimension
  comparison lifts give complete coherent choice squares. Their
  opposite-output edges are inner bridges, not outer equalities.
- [Forward](comparison/forward_observation_fibrant.ny) and
  [backward](comparison/backward_observation_fibrant.ny) observation
  lifting: the outer-contractible-slice restriction is removed when
  full pointwise comparison-fibre fibrancy is supplied. The backward one
  uses [split section lifting](boundary/fibrant_split.ny), with
  pointwise dependent pair equalities rather than outer function
  extensionality. Deriving the necessary relative-output transport
  from ordinary same-dimension lifts, and assembling the full comparison
  codata, remain open.

- [Fixed-endpoint transport](boundary/fixed_endpoint_transport.ny) and
  [split lifts](boundary/split_lifts.ny): fixed-endpoint transport of the
  relative witness suffices for the
  [forward](comparison/forward_observation_fixed_lifts.ny) and
  [backward](comparison/backward_observation_fixed_lifts.ny) observation extensions
  given ordinary same-dimension comparison lifts. At dimension zero the
  existing bridge fillers suffice for both, without the square fillers.
- [Fixed-transport obstruction](obstructions/fixed_transport_obstruction.ny):
  a family with ordinary two-way lifts, defined using a transport–lift
  structure, admits neither generic fixed-endpoint lifts nor even
  arbitrary fixed-endpoint transport. Its counterexamples do not
  establish impossibility for the specialised comparison fibres or for
  only the bridges induced by their hereditarily inhabited input slices.

- [Identity comparison](comparison/identity_comparison.ny),
  [comparison composition](comparison/comparison_composition.ny) and
  [identity actions](comparison/identity_action_tower.ny): common-source and
  common-target cancellation, reflexivity, inversion and composition
  of identity comparisons, and pre- and postcomposition of a
  FibrancyComparison without changing its equivalence. The full boundary
  action preserves the specified new first witness at every internal
  dimension. This constructs the comparison at the composed boundary
  only. The
  [local unit laws](tests/comparison_composition_probes.ny) and
  [whole-comparison conversion rejection](tests/negative_comparison_unit.ny)
  distinguish pointwise proof-pair coherence from judgmental equality
  of the full higher codata. Arbitrary fixed-endpoint transport remains open.

- [Cancellation coherence](comparison/cancellation_coherence.ny), [recursive comparison observations](comparison/comparison_observations.ny), and [comparison endpoint replacement](comparison/comparison_endpoint_replacement.ny): full dependent proof-pair cancellation triangles, recursive cancellation and unit laws, and reconstruction of a relative comparison with new prescribed endpoint comparisons over the original mathematical bridge. Forward and backward relative composition restore the independently prescribed comparisons given compatible relative identity-comparison data.
- [Replacement families](comparison/replacement_families.ny) lift this replacement to arbitrary additional boundary axes with unchanged entire first-projection maps. [Probes](tests/comparison_replacement_probes.ny) verify present method and children conversions, unit bridges, and first-projection preservation. These constructions do not supply the missing relative identity comparisons or establish fixed-opposite transport.

- [Fibrancy endpoint replacement](comparison/fibrancy_endpoint_replacement.ny) constructs a replacement bridge and its relative identity comparison with the prescribed endpoint identity comparisons, in both orientations. [Full endpoint replacement](comparison/endpoint_replacement.ny) applies this to the forward and backward fibres without an independent relative identity-comparison input, retaining all ten present methods of the first and comparison components. [Endpoint replacement tower](comparison/endpoint_replacement_tower.ny) proves preservation of the entire forward observation map at arbitrary additional boundary dimension. These constructions hold over fixed mathematical states and an existing relative witness; the replacement first bridge is chosen. They do not construct transport along varying mathematical states or arbitrary independent higher face substitutions.

- [Replacement packing](boundary/endpoint_pack.ny), [axis and product
  conversion](boundary/endpoint_axes.ny), and
  [prescribed endpoints](boundary/prescribed_endpoints.ny): construct the
  compatible replacement input from a supplied complete relative witness and
  independently chosen new endpoint values at arbitrary dimension. Both
  projections are recovered by outer equalities of complete family maps.
  [Comparison specialisation](comparison/endpoint_pack_comparison.ny)
  uses XXVIII's replacement maps. The resulting bridge has the exact prescribed
  endpoints, but its base bridge is chosen, not held fixed. The
  bridge-depth side conversions identify the other faces as images under
  the unchanged-endpoint replacement, not as the original codata values.
  Local verification of the generic modules and an adapter check with
  the historical decoder are distinguished from exact-head CI in XXIX.

- [Self-cancellation](comparison/self_cancellation.ny) relates each
  self-cancellation comparison to comparison_refl in ComparisonObsEq, with
  a [negative whole-comparison conversion control](tests/negative_self_cancellation.ny).
  [Relative identity comparison](comparison/relative_identity_comparison.ny) constructs
  the full relative identity comparison between the first bridges of
  two independently supplied full comparison witnesses on the same
  boundary, with literal identity endpoint comparisons and no chosen replacement
  first bridge. [Shared-boundary packing](boundary/fibrewise_self_product.ny) and
  [identity comparison tower](comparison/identity_comparison_tower.ny) give both
  first projection map laws and compatible self-comparison coherence data at
  arbitrary dimension. The arbitrary-dimension identity comparison still has
  the raw cancellation boundary; self-comparison coherence on all prescribed
  faces and fixed-bridge transport remain open.

- [Prescribed-bridge extension](boundary/prescribed_bridge.ny) and
  [comparison specialisation](comparison/prescribed_comparison_bridge.ny):
  a current-dimension section supplies a seed at the prescribed base bridge.
  Local opposite-endpoint replacement permits section lifting with mere
  chosen input-slice inhabitants. Both actual comparison families have
  the replacement operation at dimension zero, without a full next-dimension
  filler as an additional input. The higher operation remains open.
- [Bridge selection square obstruction](obstructions/bridge_selection_square.ny):
  complete global dimension-zero and dimension-one fillers, and fixed-base
  endpoint replacement at dimension zero, do not imply even a one-sided
  extension at dimension one, with a full seed at the prescribed bridge and
  the opposite endpoint free. This is not an obstruction for the
  specialised comparison families.

- [Fresh endpoint grids](boundary/fresh_input_pair.ny) and
  [actual child inputs](comparison/fresh_child_endpoints.ny):
  mutually inverse packing of two independent complete parameter grids,
  natural under pointwise maps. The actual backward inverse-image input
  commutes with this packing at arbitrary dimension. These simplify
  the fresh identity method's input; evaluation still needs the earlier
  supplied comparison sections. The full cube attempt remains unchecked
  (see checkpoint XXXII for the resource-bound experiment).

- [Direct fresh axes](boundary/direct_fresh_axes.ny) and
  [direct fresh parameters](boundary/direct_fresh_parameters.ny):
  invertible whole-family axis exchange without evaluating inverse
  equivalence witnesses, with complete fresh parameter packing.
  [Recursive cube first](comparison/cube_recursive_first.ny) constructs
  all twenty first-component methods from a dimension-two section, with
  actual local providers and recursive child. [Conditional seed assembly](comparison/cube_seed_assembly.ny)
  checks all forty methods using a supplied cube for the fresh methods.
  The independent recursive dependent comparison component has not yet
  completed within the local resource bound.

- [Parameterised transfer](comparison/abstract_forward_transfer.ny) and
  [comparison family](comparison/abstract_forward_family.ny): keep
  BridgeEquivInterface as a state field, with FibrancyComparison now the
  specialisation of FibrancyComparisonWithBridgeEquiv to the existing
  bridge_equiv. The representation from the original forward family has
  an identity fibre equivalence.
  The [bridge](comparison/abstract_forward_bridge.ny),
  [square](comparison/abstract_forward_square.ny) and
  [cube](comparison/abstract_forward_cube.ny) each construct both full recursive
  components. [Closed forward cube filler](comparison/abstract_forward_fill.ny)
  supplies the lower-dimension sections and pulls the full cube back to the
  actual original forward family. This establishes dimension three, not
  arbitrary dimension or the backward cube. See checkpoint XXXIV for
  local verification and the foundational regression requirement.

- [Parameterised backward transfer](comparison/abstract_backward_transfer.ny),
  [backward family](comparison/abstract_backward_family.ny) and
  [complete inverse-image grids](comparison/abstract_backward_grid.ny):
  construct actual backward transfer and child comparisons for an
  arbitrary BridgeEquivInterface, retaining the fixed source input grid
  and the outer paths in the inverse fibres. The
  [backward bridge](comparison/abstract_backward_bridge.ny),
  [square](comparison/abstract_backward_square.ny) and
  [cube](comparison/abstract_backward_cube.ny) check both dependent components,
  using the outer equality of the two first witnesses as an input to
  the recursive comparison. [Closed backward cube filler](comparison/abstract_backward_fill.ny)
  supplies the lower sections and specialises by the identity-fibre
  representation to the original backward family. Both original
  comparison families have full fillers through dimension three. No
  arbitrary-dimensional assembly theorem is inferred.

- [Unital replacement](boundary/unital_replacement.ny) closes under the relative-boundary transformation. [Specialised successor](comparison/unital_successor.ny) gives all internal-dimensional fillers and bisimulation conditional on both actual replacement units. [Native identity replacement](comparison/native_identity_replacement.ny) checks present and fresh computations, not full outer equality.
- [Observation injectivity](obstructions/observation_injectivity.ny) and [replacement unit injectivity](comparison/replacement_unit_injectivity.ny) give dimension-uniform injectivity and conditional unit reductions. [Local tuple agreement](comparison/local_tuple_agreement.ny) and [recursive traces](comparison/recursive_tuple_trace.ny) give equality of specified complete local evaluations; [trace separation](obstructions/trace_separation.ny) is mutually derivable with the fibres being outer subsingletons at its indicated dimension and is refuted for a generic example. The specialised units remain open.
- The [marked-axis](../research/checkpoints/XXXVII-MARKED-AXIS-COALGEBRA.md) and [stratified-universe](../research/checkpoints/XXXVII-STRATIFIED-UNIVERSE.md) notes give external conditional semantics. [Marked dependent fields](comparison/marked_dependent_fields.ny), [corecursion equations](comparison/marked_corecursion.ny), and [outer graph equivalence](foundations/outer_graph_equivalence.ny) are checked native probes, not a complete native model or independent metatheory.

## Verification and history

From the repository root run:

    python3 verify.py check /absolute/path/to/narya --suite fibrancy
    python3 verify.py format --check /absolute/path/to/narya --suite fibrancy

Use the pinned revision in pins.json and nonmodal parametric mode.
The standard CI check job also uploads a source-only Git archive of its
exact checked commit for one day. Its tar commit ID can be compared with
the verification tree's commit. Obtain the compiler separately using the
existing pins; the source archive contains no compiler binary. Every
source is registered by its path relative to the suite root in tests.json.
Accepted and rejected source files are checked against their actual
expectations. Historical checkpoint notes are in
[research/checkpoints](../research/checkpoints/README.md). The archived JSON
reports remain here with unchanged bytes; replay uses the original tagged
snapshot, not the relocated source paths. The historical runner wrappers
still call that replay.

No independent productivity, positivity, consistency, stratification or
universe fibrancy theorem is claimed. See the root README for all open
research obligations.
