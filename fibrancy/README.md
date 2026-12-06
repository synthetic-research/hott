# Higher fibrancy: mathematical development

## Principal argument and open construction

For an equivalence e : Eqv A B, the goal is the specialised higher
bisimulation between isFibrant A and isFibrant B with relation FibIso A B e.
The checked current criterion is mutual derivability, not an unconditional proof:

    diagonal_comparison_bisim : ComparisonDiagonalLifts -> FibBisimulation
    diagonal_comparison_from_bisim : FibBisimulation -> ComparisonDiagonalLifts

For either comparison family G, let S_n and F_n be the base and fibre of
boundary_n(n,G). For every internal dimension n, arbitrary base bridge
p : Br S_n s0 s1 and prescribed a : F_n(s0), the right operation returns
a pair (b : F_n(s1), w : rel F_n p a b); the left operation is dual.
The opposite witness is chosen, but every supplied face is retained.
The still-open obligation is to construct these operations uniformly.
Do not use the conditional lifts_from_two_depths as a circular induction.

### Reading path

1. [Outer equality and equivalence](foundations/outer_fragment.ny),
   [bridge equivalence](foundations/bridge_iso.ny), and
   [fibrancy and comparison](foundations/transfer.ny).
2. [Hereditary inhabitance](boundary/uniform_local.ny),
   [inner contraction](foundations/inner_contract.ny),
   [full fibre criterion](comparison/inner_criterion.ny), and
   [Total criterion](comparison/total_criterion.ny).
3. [Boundary tower](boundary/boundary_tower.ny) and
   [comparison tower](comparison/comparison_tower.ny): arbitrary prescribed
   relative fibres are represented at successor depth, with dimension
   bridges handled by constructor induction.
4. [Fixed-signature interpreter](boundary/closed_lift_presentation.ny):
   right.p, left.p, next.p yield actual isFibrant through five fixed clauses,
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
| [comparison](comparison/) | Specialised comparison theory, criteria and alternative uniform assembly constructions | 65 |
| [examples](examples/) | Concrete directional, square and lift-interpreter constructions, with their supporting definitions | 9 |
| [obstructions](obstructions/) | Proven nonmodal reconstruction, section-lifting, relative-transport and successor obstructions | 5 |
| [tests](tests/) | Positive conversion regressions and expected compiler rejections | 17 |

These are subjects, not enforced architectural layers: imports follow actual
mathematical dependencies. An alternative construction is not an unsuccessful
experiment merely because it lies outside the current principal import closure.
All 139 modules are registered for verification; none was discarded.

## Supporting results

- [Forward square](examples/square15.ny) and
  [reverse square](examples/back_square_fill.ny): arbitrary compatible
  prescribed faces, both complete components and directional conversion laws.
- [Uniform selection](boundary/uniform_selection.ny) and
  [reverse selection](comparison/reverse_selection_uniform.ny): full compatible
  inverse-image choice grids with contraction.
- [Projected successors](comparison/comparison_steps_uniform.ny),
  [fresh nonrecursive observations](comparison/fresh_local_uniform.ny),
  [fresh child transitions](comparison/fresh_child_uniform.ny), and
  [reverse alignment](comparison/fresh_first_factor.ny): internal constructions
  supporting an alternative assembler, not joint realisation or full filling.
- [Dependent decomposition](comparison/comparison_decomposition.ny) and
  [comparison requests](comparison/comparison_requests.ny): actual full
  comparison fibres are equivalent to dependent pairs over their first
  observations; the reverse path-aware comparison interface is conditional.
- [Root obstruction](obstructions/root_eta.ny) and
  [joint projection obstruction](obstructions/fresh_root_probe.ny): no generic
  outer left inverse to the specified forgetful projection; not specialised
  eta refutations. [Method forwarding control](tests/negative_fib_copy_eta.ny)
  rejects judgmental eta, not propositional eta.

- [One-sided section lifting](boundary/section_lifts.ny) and
  [forward Step lifting](comparison/forward_step_lifts.ny): a constructive
  restricted extension at arbitrary internal depth, using the prescribed
  source section and contractible related-input slices. Only the already
  unconditional Actual packages use next-depth fillers; comparison lifts
  are supplied at the same depth. The full comparison bridge is still open.
- [Section-lift obstruction](obstructions/section_lift_obstruction.ny):
  pointwise two-way lifts and a pointwise section do not imply even a
  right lift of ordinary or split sections along arbitrary input relations.
  This does not refute the specialised comparison lifting problem.

- [Fibrant slices](boundary/fibrant_slices.ny),
  [dependent sums](boundary/fibrant_sigma.ny) and
  [dependent functions](boundary/fibrant_pi.ny): hereditary inhabitance
  of the complete related-input slices, and full fixed-signature
  fibrancy constructions for dependent sums and functions.
- [Actual Step inputs](comparison/step_input_fibrancy.ny) and
  [choice coherence](boundary/section_coherence.ny): the forward
  packed inputs are fibrant at every depth, and ordinary same-depth
  comparison lifts give complete coherent choice squares. Their
  opposite-output edges are inner bridges, not outer equalities.
- [Forward](comparison/forward_step_fibrant.ny) and
  [reverse](comparison/backward_step_fibrant.ny) projected Step
  lifting: the outer-contractible-slice restriction is removed when
  full pointwise comparison-fibre fibrancy is supplied. The reverse
  uses [split section lifting](boundary/fibrant_split.ny), with
  pointwise dependent pair equalities rather than outer function
  extensionality. Deriving the necessary relative-output transport
  from ordinary same-depth lifts, and assembling the full comparison
  codata, remain open.

- [Fixed-opposite transport](boundary/relative_rebase.ny) and
  [split reconstruction](boundary/split_rebase.ny): the restricted
  relative witness transport suffices for the actual
  [forward](comparison/forward_step_rebase.ny) and
  [reverse](comparison/backward_step_rebase.ny) projected Step extensions
  given ordinary same-depth comparison lifts. At depth zero the
  existing bridge fillers suffice for both, without the square fillers.
- [Fixed-transport obstruction](obstructions/fixed_transport_obstruction.ny):
  a family with ordinary two-way lifts, defined using weak fibrancy,
  admits neither generic full fixed-opposite relative lifts nor even
  arbitrary fixed-opposite witness transport. Its counterexamples do
  not establish impossibility for the specialised comparison fibres or
  for only the bridges induced by their Total input slices.

- [Identity comparison](comparison/identity_comparison.ny),
  [comparison rebasing](comparison/comparison_rebase.ny) and
  [boundary actions](comparison/rebase_tower.ny): common-source and
  common-target cancellation, reflexivity, inversion and composition
  of identity comparisons, and pre-/postcomposition of an actual
  FibIso without changing its equivalence. The full boundary action
  preserves the specified new first witness at every internal depth.
  This constructs the code at the composed boundary only. The
  [local unit laws](tests/rebase_probes.ny) and
  [whole-code conversion rejection](tests/negative_comparison_unit.ny)
  distinguish pointwise proof-pair coherence from judgmental equality
  of the full higher codata. Arbitrary fixed-opposite transport remains open.

- [Cancellation coherence](comparison/cancellation_coherence.ny), [recursive code observations](comparison/code_observations.ny), and [endpoint-code replacement](comparison/code_boundary_rebase.ny): full dependent proof-pair cancellation triangles, recursive cancellation and unit laws, and reconstruction of a relative comparison with new prescribed endpoint codes over the original mathematical bridge. Forward and backward relative composition restore the independently prescribed codes given compatible relative identity-comparison data.
- [Full-fibre code patches](comparison/relative_code_patch.ny) lift this replacement to arbitrary additional boundary axes with unchanged entire first-projection maps. [Probes](tests/code_patch_probes.ny) verify present method and child conversions, actual unit bridges, and first-projection preservation. These constructions do not supply the missing relative identity comparisons or establish fixed-opposite transport.

- [Fibrancy bridge patch](comparison/fibrancy_bridge_patch.ny) constructs a replacement bridge and its relative identity code with the prescribed endpoint identity comparisons, in both orientations. [Full endpoint replacement](comparison/endpoint_patch.ny) applies this to the actual forward and reverse fibres without an independent relative identity-code input, retaining all ten present methods of the first and comparison components. [Endpoint patch tower](comparison/endpoint_patch_tower.ny) proves preservation of the entire longitudinal Step projection map at arbitrary additional boundary depth. These constructions hold over fixed mathematical states and an existing relative witness; the replacement first bridge is chosen. They do not construct transport along varying mathematical states or arbitrary independent higher face substitutions.

- [Replacement packing](boundary/endpoint_pack.ny), [axis and product
  conversion](boundary/endpoint_axes.ny), and
  [exact endpoint requests](boundary/endpoint_request.ny): construct the
  compatible patch input from a supplied complete relative witness and
  independently chosen new endpoint values at arbitrary depth. Both
  projections are recovered by outer equalities of complete family maps.
  [Comparison specialization](comparison/endpoint_pack_comparison.ny)
  uses XXVIII's patch maps. The resulting bridge has the exact requested
  endpoints, but its base bridge is chosen, not held fixed. The
  bridge-depth side conversions identify the other faces as images under
  the unchanged-endpoint patch, not as the original codata values.
  Local verification of the generic modules and an adapter check with
  the historical decoder are distinguished from exact-head CI in XXIX.

- [Self-cancellation](comparison/self_cancellation.ny) relates each actual
  self-cancellation code to the identity comparison in CodeObsEq, with
  a [negative whole-code conversion control](tests/negative_self_cancellation.ny).
  [Relative calibration](comparison/relative_calibration.ny) constructs
  the full relative identity comparison between the first bridges of
  two independently supplied full comparison witnesses on the same
  boundary, with literal identity endpoint codes and no chosen replacement
  first bridge. [Shared-boundary packing](boundary/twin_boundary.ny) and
  [calibration tower](comparison/calibration_tower.ny) give both first
  projection map laws and compatible self-normalization data at arbitrary
  depth. The arbitrary-depth calibration still has the raw cancellation
  boundary; normalization of all prescribed faces and fixed-bridge
  transport remain open.

- [Prescribed-bridge extension](boundary/prescribed_bridge.ny) and
  [comparison specialisation](comparison/prescribed_comparison_bridge.ny):
  a current-depth section supplies a seed at the prescribed base bridge.
  Local opposite-endpoint replacement permits section lifting with mere
  chosen input-slice inhabitants. Both actual comparison families have
  the replacement operation at depth zero, without a full next-depth
  filler as an additional input. The higher operation remains open.
- [Weak total square obstruction](obstructions/weak_total_square.ny):
  complete global depth-zero and depth-one fillers, and fixed-base
  endpoint replacement at depth zero, do not imply even a one-sided
  extension at depth one, with a full seed at the prescribed bridge and
  the opposite endpoint free. This is not an obstruction for the
  specialised comparison families.

- [Fresh endpoint grids](boundary/fresh_input_pair.ny) and
  [actual child inputs](comparison/fresh_child_endpoints.ny):
  mutually inverse packing of two independent complete parameter grids,
  natural under pointwise maps. The actual reverse inverse-image input
  commutes with this packing at arbitrary dimension. These simplify
  the fresh identity method's input; evaluation still needs the earlier
  supplied comparison sections. The full cube attempt remains unchecked
  (see checkpoint XXXII for the resource-bound experiment).

- [Direct fresh axes](boundary/direct_fresh_axes.ny) and
  [direct fresh parameters](boundary/direct_fresh_parameters.ny):
  invertible whole-family axis exchange without evaluating inverse
  equivalence witnesses, with complete fresh parameter packing.
  [Recursive cube first](comparison/cube_recursive_first.ny) constructs
  all twenty first-component methods from a depth-two section, with
  actual local providers and recursive child. [Conditional seed assembly](comparison/cube_seed_assembly.ny)
  checks all forty methods using a supplied cube for the fresh methods.
  The independent recursive dependent comparison component has not yet
  completed within the local resource bound.

- [Parameterised transfer](comparison/abstract_next_transfer.ny) and
  [comparison family](comparison/abstract_next_family.ny): keep NextIso
  as a state field, with FibIso now the specialisation of FibIsoWithNext
  to the existing next. The representation from the original forward
  family has an identity fibre equivalence.
  The [bridge](comparison/abstract_bridge.ny),
  [square](comparison/abstract_square.ny) and
  [cube](comparison/abstract_cube.ny) each construct both full recursive
  components. [Closed forward cube filler](comparison/abstract_forward_fill.ny)
  supplies the lower-depth sections and pulls the full cube back to the
  actual original forward family. This establishes depth three, not
  arbitrary dimension or the reverse cube. See checkpoint XXXIV for
  local verification and the foundational regression requirement.

- [Parameterised reverse transfer](comparison/abstract_back_transfer.ny),
  [reverse family](comparison/abstract_back_family.ny) and
  [complete inverse-image grids](comparison/abstract_back_grid.ny):
  construct actual reverse transfer and child comparisons for arbitrary
  NextIso, retaining the fixed source input grid and the outer paths in
  the inverse fibres. The [reverse bridge](comparison/abstract_back_bridge.ny),
  [square](comparison/abstract_back_square.ny) and
  [cube](comparison/abstract_back_cube.ny) check both dependent components,
  using the outer equality of the two first witnesses as an input to
  the recursive comparison. [Closed reverse cube filler](comparison/abstract_backward_fill.ny)
  supplies the lower sections and specialises by the identity-fibre
  representation to the original backward family. Both original
  comparison families have full fillers through depth three. No
  arbitrary-dimensional assembly theorem is inferred.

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
