# Computational HoTT research

A formal investigation of computational univalent dependent type theory, or computational homotopy type theory (HoTT). Its objective is a computational formulation of HoTT in which identity and univalence have intrinsic computational rules, without a separately postulated interval or geometric shapes as the fundamental representation of identity. Its candidate theory is higher observational type theory (HOTT), as implemented in Narya. This is a research development, not a completed proof assistant, a proof of consistency, or a claim that a particular geometric model is the final foundation.

## Principal mathematical result

The [fibrancy development](fibrancy/README.md) establishes **mutual derivability** between the internal one-sided comparison lifting criterion and the specialised higher bisimulation statement:

    ComparisonDiagonalLifts  <=>  ComparisonBisimulation

Both directions are checked in [diagonal_lifts.ny](fibrancy/comparison/diagonal_lifts.ny). This is not an equivalence of witness types and neither type has an unconditional inhabitant established here.

**Previous research target (paused):** construct `ComparisonDiagonalLifts`. At any internal dimension, for either comparison family, extend a given witness over an arbitrary bridge of boundary states, choosing the opposite witness and a complete compatible bridge together. The fixed-signature interpreter [closed_lift_presentation.ny](fibrancy/boundary/closed_lift_presentation.ny) interprets such lift data and full relative-fibre representations into `isFibrant` witnesses, without a variable-dimensional comatch. No new axiom or proof hole is introduced for the open target.

Research proceeds under the [research protocol](research/PROTOCOL.md). Exploration is open, and an increment testing one hypothesis is approved before it starts. Formal research is suspended: numbered checkpoints stopped after XXXIX, and the [retrospective](research/RETROSPECTIVE.md) records the decision and the condition for resuming. No research direction is approved. Findings from exploration that are worth keeping are in the [reading notes](research/READING.md).

## Current theory

Several lines of partial results approach that target. This section states what the sources now prove; the [checkpoint notes](research/checkpoints/README.md) record how each result was reached. Paths are relative to [fibrancy/](fibrancy/README.md), and the terms are defined in the [glossary](#glossary).

### One-sided lifts of observations

A relative bridge of either comparison family determines its observations: its right and left compatible sections and its child comparisons (`ForwardObservations`, `BackwardObservations`). Assembly constructs a full bridge realising given observations, and observing that bridge gives them back by reflexivity. Whether assembling a bridge's observations gives back the bridge itself is the separate η principle, `ForwardObservationEta` or `BackwardObservationEta`, which is neither proved nor refuted.

- **Sections.** `section_right` and `section_left` ([boundary/section_lifts.ny](fibrancy/boundary/section_lifts.ny)) extend a given section along a bridge of section shapes, choosing the opposite section together with its bridge, when the complete related-input slices are outer-contractible. Pointwise lifts alone do not suffice: [obstructions/section_lift_obstruction.ny](fibrancy/obstructions/section_lift_obstruction.ny) refutes even a right lift of ordinary or split sections along arbitrary input relations, for an inhabited constant pointwise family with identity input equivalences.
- **Forward observations at every dimension.** With these section lifts, the forward observations extend at every internal dimension using only same-dimension comparison lifts, under the same contractibility hypothesis (`forward_observation_right_n` and `forward_observation_left_n` in [comparison/forward_observation_lifts.ny](fibrancy/comparison/forward_observation_lifts.ny)). This lifts the observations, not the full comparison codata.
- **Fibrant relations.** The complete slices of a fibrant relation are hereditarily inhabited ([boundary/fibrant_slices.ny](fibrancy/boundary/fibrant_slices.ny)), and dependent sums and functions of fibrant families are fibrant with the fixed signature ([boundary/fibrant_sigma.ny](fibrancy/boundary/fibrant_sigma.ny), [boundary/fibrant_pi.ny](fibrancy/boundary/fibrant_pi.ny)). The input slices of the forward observations are hereditarily inhabited at every internal dimension without comparison lifts ([comparison/observation_input_fibrancy.ny](fibrancy/comparison/observation_input_fibrancy.ny)), and same-dimension lifts give coherent choice squares ([boundary/section_coherence.ny](fibrancy/boundary/section_coherence.ny)). If every pointwise comparison fibre is fibrant, the forward and backward observations lift without the contractibility hypothesis ([comparison/forward_observation_fibrant.ny](fibrancy/comparison/forward_observation_fibrant.ny), [comparison/backward_observation_fibrant.ny](fibrancy/comparison/backward_observation_fibrant.ny)).
- **Fixed-endpoint transport.** Ordinary same-dimension lifts together with fixed-endpoint transport (`FixedEndpointTransport`, [boundary/fixed_endpoint_transport.ny](fibrancy/boundary/fixed_endpoint_transport.ny)) suffice to extend both the forward and the backward observations ([comparison/forward_observation_fixed_lifts.ny](fibrancy/comparison/forward_observation_fixed_lifts.ny), [comparison/backward_observation_fixed_lifts.ny](fibrancy/comparison/backward_observation_fixed_lifts.ny)). At dimension zero the bridge fillers supply the transport without the square fillers. Fixed-endpoint transport does not follow from ordinary lifts in general: [obstructions/fixed_transport_obstruction.ny](fibrancy/obstructions/fixed_transport_obstruction.ny) gives a nonmodal counterexample built from a transport–lift structure. This does not refute it for the comparison families, or for the bridges of their hereditarily inhabited input slices.

Open: obtain fixed-endpoint transport for the comparison families from ordinary comparison lifts or from the specialised comparison structure.

### Identity comparisons and endpoint replacement

- **Identity comparisons.** Cancelling a common source or target of two fibrancy comparisons gives an identity comparison ([comparison/identity_comparison.ny](fibrancy/comparison/identity_comparison.ny)). Composing a comparison with an identity comparison on either side gives a comparison over the same equivalence with the new fibrancy structure at that end ([comparison/comparison_composition.ny](fibrancy/comparison/comparison_composition.ny)), and the action at every internal dimension keeps the given new first witness ([comparison/identity_action_tower.ny](fibrancy/comparison/identity_action_tower.ny)). The unit laws hold for local proof pairs, but the judgmental unit law for the whole codata is rejected ([tests/negative_comparison_unit.ny](fibrancy/tests/negative_comparison_unit.ny)).
- **Observation-wise laws.** Cancellation and unit laws hold recursively for observation-wise equality of comparisons, `ComparisonObsEq` ([comparison/comparison_observations.ny](fibrancy/comparison/comparison_observations.ny), [comparison/cancellation_coherence.ny](fibrancy/comparison/cancellation_coherence.ny)).
- **Endpoint replacement.** A relative comparison's given endpoint comparisons can be replaced while its bridge of mathematical data stays fixed ([comparison/comparison_endpoint_replacement.ny](fibrancy/comparison/comparison_endpoint_replacement.ny)), and the first-projection maps are preserved through arbitrary additional boundary axes ([comparison/replacement_families.ny](fibrancy/comparison/replacement_families.ny)). Relative composition with cancellation restores the original endpoint comparisons when the relative identity comparison is supplied. Over fixed mathematical states, [comparison/fibrancy_endpoint_replacement.ny](fibrancy/comparison/fibrancy_endpoint_replacement.ny) constructs the replacement bridge together with its relative identity comparison from an existing bridge and the two endpoint identity comparisons, so that it need not be supplied. Both full endpoint replacements ([comparison/endpoint_replacement.ny](fibrancy/comparison/endpoint_replacement.ny)) keep every existing-axis observation, and the whole forward observation map is preserved through arbitrary additional boundary axes ([comparison/endpoint_replacement_tower.ny](fibrancy/comparison/endpoint_replacement_tower.ny)). The replacement's first bridge is chosen, not given, and the additional boundary data must lie in the replacement's domain.
- **Given endpoints.** The replacement input comes uniformly from an existing complete relative witness and independently given endpoint values. Pack and unpack maps for complete axes and products have outer round-trip laws ([boundary/endpoint_pack.ny](fibrancy/boundary/endpoint_pack.ny), [boundary/endpoint_axes.ny](fibrancy/boundary/endpoint_axes.ny)), and `bridge_with_given_endpoints` ([boundary/given_endpoints.ny](fibrancy/boundary/given_endpoints.ny)) gives, at every internal dimension, a bridge whose endpoints are exactly the given states and witnesses. It chooses a new base bridge, and its side laws show the other two faces as replacements with unchanged endpoint values, not necessarily the original faces.
- **Same-boundary identity comparisons.** Self-cancellation agrees with `comparison_refl` observation-wise ([comparison/self_cancellation.ny](fibrancy/comparison/self_cancellation.ny)) but not judgmentally ([tests/negative_self_cancellation.ny](fibrancy/tests/negative_self_cancellation.ny)). Between the first bridges of two full comparisons on the same boundary there is a relative identity comparison with the literal identity comparisons at both endpoints, which changes neither first bridge ([comparison/relative_identity_comparison.ny](fibrancy/comparison/relative_identity_comparison.ny)). Packing over the fibrewise self-product ([boundary/fibrewise_self_product.ny](fibrancy/boundary/fibrewise_self_product.ny)) extends this to every internal dimension ([comparison/identity_comparison_tower.ny](fibrancy/comparison/identity_comparison_tower.ny)), recovering both first projections by equalities of whole maps, with self-comparison coherence data on the given faces.

Open: transport along the hereditarily inhabited input slices, which can change the underlying comparison states; and self-comparison coherence on all proper faces that keeps an arbitrary given base bridge.

### Given bridges and fillers through dimension three

- **Given-bridge extension.** A section at any dimension provides a seed along an arbitrary given base bridge ([boundary/given_bridge.ny](fibrancy/boundary/given_bridge.ny)); extending that seed by replacing both endpoints would suffice for a successor filler. Both comparison families have fixed-base endpoint replacement at dimension zero, and a section extends using only chosen related inputs, ordinary lifts and local endpoint replacement, without transport along varying input states ([comparison/given_comparison_bridge.ny](fibrancy/comparison/given_comparison_bridge.ny)).
- **Bridge selection.** Complete lower-dimension fillers and dimension-zero endpoint replacement do not imply even next-dimension one-sided extension with the opposite witness freely chosen, despite an explicit seed at the given bridge ([obstructions/bridge_selection_square.ny](fibrancy/obstructions/bridge_selection_square.ny)). This is not an obstruction for the comparison families themselves.
- **Fresh endpoint grids.** Two independent complete fresh endpoint grids pack and unpack by mutually inverse maps, natural under pointwise maps at arbitrary internal dimension ([boundary/fresh_input_pair.ny](fibrancy/boundary/fresh_input_pair.ny)). The forward child inputs and backward inverse-image inputs admit this simpler representation ([comparison/fresh_child_endpoints.ny](fibrancy/comparison/fresh_child_endpoints.ny)).
- **Forward cube.** From a dimension-two full comparison section, all twenty methods of the first fibrancy component of an arbitrary forward cube check, with unconditional fresh local providers and a recursive fresh child ([comparison/cube_recursive_first.ny](fibrancy/comparison/cube_recursive_first.ny)). Parameterising the comparison type over the bridge equivalence (`FibrancyComparisonWithBridgeEquiv`) and carrying that parameter in the mathematical state gives a complete closed forward filler at dimension three, `forward_cube_fill : FillAt cube_dimension_three ForwardFamily` ([comparison/abstract_forward_fill.ny](fibrancy/comparison/abstract_forward_fill.ny)). `FibrancyComparison` keeps its name and signature as the specialisation to `bridge_equiv`.
- **Backward cube.** The same parameterisation, with no further foundational change, gives the complete closed backward filler `backward_cube_fill : FillAt cube_dimension_three BackwardFamily` ([comparison/abstract_backward_fill.ny](fibrancy/comparison/abstract_backward_fill.ny)). Outer path induction defines the relative child equivalence, and a contractible complete grid over fixed source inputs aligns the first component before each recursive comparison call. Both comparison families therefore have checked fillers through dimension three.

### Dimension-uniform conditional reduction

- **Unital endpoint replacement.** [unital_replacement.ny](fibrancy/boundary/unital_replacement.ny) proves that a full outer self-replacement unit closes under the boundary-family transformation and gives an internal successor at every `Dim`. [unital_successor.ny](fibrancy/comparison/unital_successor.ny) specialises this to the comparison replacement algorithms, deriving all fillers and bisimulation from `ForwardReplacementUnit` and `BackwardReplacementUnit` as explicit parameters. Neither unit is established.
- **Native identity replacement.** [native_identity_replacement.ny](fibrancy/comparison/native_identity_replacement.ny) verifies existing-axis and fresh-axis local computations and exact recursive fresh-child forwarding. [The full native conversion probe](fibrancy/tests/negative_native_identity_replacement.ny) is rejected. This does not refute propositional outer equality.

- **Injectivity and finite traces.** [Observation injectivity](fibrancy/obstructions/observation_injectivity.ny) propagates a supplied proof of fibrewise injectivity through arbitrary relative boundaries and refutes injectivity for the generic forgetful Root and Joint observers. [Replacement unit injectivity](fibrancy/comparison/replacement_unit_injectivity.ny) relates observation η to injectivity of the observations and derives the replacement units from it. [Local tuple agreement](fibrancy/comparison/local_tuple_agreement.ny) and [recursive tuple traces](fibrancy/comparison/recursive_tuple_trace.ny) establish agreement for the specified complete local evaluations at arbitrary internal dimensions and finite trace lengths. [Trace separation](fibrancy/obstructions/trace_separation.ny) is mutually derivable with the fibres being outer subsingletons at the indicated dimension, and unrestricted trace separation is refuted. Neither agreement nor the generic obstruction decides the specialised units.

Open: the specialised unit hypotheses or another unconditional dimension-uniform construction.

### External semantic investigation

[Checkpoint XXXVII](research/checkpoints/CHECKPOINT-XXXVII.md) concludes at XXXVII-N. The [marked-axis coalgebra note](research/checkpoints/XXXVII-MARKED-AXIS-COALGEBRA.md) constructs an external presheaf-slice functor, its Yoneda splitting, substitution laws and final coalgebra. Terminality of the comparison families remains conditional on the native signature interpretation and local terminality. The [stratified-universe note](research/checkpoints/XXXVII-STRATIFIED-UNIVERSE.md) gives a small-family classifier and size argument with a schematic level audit, not a checked level assignment. Narya's current unrestricted Type:Type is not modelled by this hierarchy. The checked [marked field](fibrancy/comparison/marked_dependent_fields.ny), [child](fibrancy/comparison/marked_corecursion.ny) and [outer graph](fibrancy/foundations/outer_graph_equivalence.ny) probes are specific equations, not a general soundness or productivity theorem. No semantic equality is promoted to a syntactic proof.

## Established results and available theory

| Development | Checked result and scope |
| --- | --- |
| [Native computation](native/README.md) | Generic forward and backward univalence transport compute judgmentally in the tested native HOTT construction; the tested derived J has typal beta but not the proposed generic strict beta. |
| [Indexed M-type obstruction](obstruction/TECHNICAL-NOTE.md) | The universal comparison forces outer uniqueness and inverse transport; a crisp modal counterexample refutes the forward-only principle. Restricted strict-label lifting has a criterion with selected branches. |
| [Fibrancy](fibrancy/README.md) | Specialised transfer, complete arbitrary-boundary forward and backward fillers through dimension three, conditional dimension-uniform successor from the replacement units, hereditary inhabitance of compatible-section packages, exact fibre-fibrancy and internal all-dimensional filling criteria, and the fixed-signature one-sided lift criterion. |
| [Higher-codata obstructions](fibrancy/obstructions/) | Internal nonmodal refutations of a generic outer left inverse for particular forgetful projections, including the joint square projections. These do not refute the observation η laws or an assembler retaining fresh observations. |
| [Cubical Agda probes](agda/README.md) | Prepared but not independently executed. |

The primary argument and its source-level dependencies are described in [fibrancy/README.md](fibrancy/README.md). Supporting theory and alternative approaches remain in the library even when they are not imported by the principal criterion. [Historical checkpoints](research/checkpoints/README.md) preserve the research chronology; archived reports and their tagged replay snapshot remain unchanged. The notes use the names of their time, and [research/checkpoints](research/checkpoints/README.md#names) maps them to the current ones. Invocation counts are not counts of independent mathematical theorems.

## Glossary

| Term | Meaning |
| --- | --- |
| outer, inner | Outer notions use Narya's equality `eq` and its dependent form `eqd`; inner notions are built from bridges `Br`. Unprefixed equality-based names, such as `Eqv`, `Contr` and `Fibre`, are outer. |
| fibrancy comparison | `FibrancyComparison A B e Af Bf` relates fibrancy structures `Af : isFibrant A` and `Bf : isFibrant B` over an equivalence `e : Eqv A B`, field by field (`trr`, `liftr`, `trl`, `liftl`, and `id` for the bridge types). `Comparison s` is the same over a packed `ComparisonState`. |
| comparison bisimulation | `ComparisonBisimulation`: for every equivalence `e`, `FibrancyComparison A B e` is a higher bisimulation (`isBisim`) between `isFibrant A` and `isFibrant B`. |
| identity comparison | A comparison over `id_eqv A`; `comparison_refl` compares a fibrancy structure with itself. |
| forward, backward | The two comparison families, `ForwardFamily` and `BackwardFamily`, and the constructions on each. Forward transfers fibrancy from A to B along `e` (`forward_transfer`); backward transfers it from B to A. |
| family, boundary | A `Family` is a base type with a fibre over each point. A boundary (`BoundaryBase G`) is two states, a bridge between them and a point of the fibre over each end; in the boundary family the fibre over a boundary holds the bridges that fill it. |
| dimension | `boundary_n n G` iterates the boundary family n times. Terms suffixed `_n` take this internal dimension. |
| observations | The projectable right and left compatible sections and child comparisons of a relative bridge (`ForwardObservations`, `BackwardObservations`). Assembly (`assemble_forward_observations`) constructs a full bridge realising given observations, and observing it gives them back by `rfl`. |
| observation η | `ForwardObservationEta` and `BackwardObservationEta`: assembling the observations of a bridge gives back that bridge. Reconstruction is a separate principle from assembly, and these are hypotheses. |
| hereditarily inhabited | `Hereditary A`: an element of A and, for all a0 and a1, a hereditarily inhabited bridge type `A.2 a0 a1`, recursively. |
| `Outer11`, `Hereditary11` | Conditions on both families of fibres of a relation `R : A → B → Type`. `Outer11` asks that every fibre be outer-contractible, a one-to-one correspondence in the outer sense. `Hereditary11` asks only that every fibre be hereditarily inhabited. It is logically equivalent to `isBisim` (`bisim_from_hereditary11`, `hereditary11_from_bisim`) and gives no outer uniqueness. |
| compatible section | A `SectionSpec` gives an equivalence `e : Eqv A B`, a family `O` over B, and a relation between each point of A and the fibre of `O` over its image whose local fibres are contractible. A `CompatibleSection` is a section of `O` with witnesses that it satisfies the relation. A `WeakSectionSpec` asks only that the local fibres be hereditarily inhabited. |
| transport–lift structure | `TransportLiftStructure A`: `isFibrant A` without its `id` field, that is, transports and lifts in both directions with no condition on the bridge types. |
| fixed-endpoint lift | `FixedEndpointLift G` holds one endpoint fixed, a state `s` and a fibre point over it, and lifts fillers along a bridge between two boundaries that share that endpoint: as their target in `right`, as their source in `left`. `FixedEndpointTransport G` returns only the filler. |
| fibrewise self-product | `FibrewiseSelfProduct G`: the family s ↦ `G.fibre s` × `G.fibre s` over the same base, the kernel pair of G's projection. |
| self-comparison coherence | `SelfComparisonCoherenceFibre A`: a fibrancy structure on A, a comparison of it with itself over `id_eqv A`, and an observation-wise identification (`ComparisonObsEq`) of that comparison with `comparison_refl`. |
| existing axis, fresh axis | An n-dimensional cell has n existing axes. A higher field such as `.trr.p` is taken either along one of them, in a comatch clause such as `.trr.1 ↦ …`, or along a fresh axis, an additional bridge direction added by degeneracy as in `CompleteFamily`, in a clause such as `.trr.p ⤇ …`. Earlier notes call existing axes present. |
| marked axis, remaining dimension | The one axis singled out, here the axis a higher field is taken along: the fresh axis or one of the existing ones (`MarkedAxis n`, with `ExistingAxis n` for the existing ones). The remaining dimension is the dimension left after it (`remaining_dimension`). Earlier notes say residual dimension. |
| field, clause | A field belongs to a codatatype's signature, such as `.trr.p` in `isFibrant`. A clause defines a field in a comatch, such as `.trr.1 ↦ …`; at dimension n a higher field has one clause for each of its n + 1 marked axes. |
| given, chosen | Given data is supplied and must be matched exactly, such as a given boundary; chosen data is picked by the construction. Earlier notes say prescribed for given. |
| witness data | Data read off a given witness (`witness_clause_table`), as opposed to canonical data computed from the state alone (`canonical_clause_table`). Earlier notes say actual, often only for emphasis. |
| clause machine | `ClauseMachine` describes a filler by its answers to requests, each a sequence of child steps followed by one local observation. In state `machine_canonical.` it answers with canonical observation data computed from the state alone. That is observation data, not a canonical inhabitant of the higher codatatype, which does not follow from it. In state `machine_witness. w` it reads each answer off the given witness `w`. Earlier notes call the two states generate and reuse. |
| crossing | A restriction that carries an interior request into the given boundary. The crossing law says that the answer computed inside, once restricted, agrees with the given boundary data. The `*_crossing` lemmas, such as `existing_clause_low_crossing`, are its face cases. |

Names follow these conventions:

- snake_case for terms and file names, and PascalCase for types and type families, including values of `Family`; UK spelling, such as fibre and centre.
- `_n` marks a term indexed by the internal dimension, and `…At` a type specialised to a dimension, a bridge (`RightLiftAt`) or a point (`PairAt`).
- Theorems are named `conclusion_from_hypothesis`, counterexamples `no_…`, and the probe constants of expected rejections `bad_…`.
- Unprefixed equality-based notions are outer; `Pair` is the dependent pair.
- Wherever a construction exists in both directions, its name says forward or backward.
- "Code" is used only in the encode–decode sense, and "Obs" abbreviates observation.
- Each operation has one verb: transport, lift, fill, compose, replace, reindex, pack and unpack, project, assemble, observe.

## Working on the proofs

Use Narya directly. For day-to-day work, build it natively at the pinned revision 900e3a04 by following Narya's [instructions for compiling from source](https://narya.readthedocs.io/en/latest/installation.html) (OCaml 5.3 with opam and dune); `narya -version` should then name that commit. Run it from the suite root with the file's flag set from [tests.json](tests.json), for example:

    cd fibrancy
    narya -parametric -direction p,rel,Br -source-only -no-write-compiled comparison/diagonal_lifts.ny

The flag set `hott` means no flags, `parametric` is `-parametric -direction p,rel,Br`, and `modal` adds `-discrete-spatial`. Narya also rewrites each file named on its command line in its own layout, the one this repository uses (see [Layout](#layout)), unless the file has errors. It keeps the previous text as `<file>.bak.N`, which Git ignores. Pass `-no-reformat` to keep the file as it is.

Narya saves each file it checks as a compiled `.nyo` file, which Git ignores, and reuses it while the file and its imports are unchanged, so rechecking after an edit is fast. Its cache does not distinguish mode theories, though: a file compiled with `-discrete-spatial` is reused in a session without it, and the other way round, even where it would not typecheck. In obstruction/tests, where modal and non-modal files share imports, run the modal files with `-source-only -no-write-compiled` so that they neither read nor leave compiled files. The two commands below never use the cache.

To add a file, list its path relative to the suite root in tests.json with its flag set. All `.ny` files anywhere in the repository must be registered. An expected rejection also names its probe constant, the error code, and text the error must contain.

## Layout

The Narya sources are in the layout of Narya's own formatter at the pinned revision. Narya fits lines into 75 columns where it can; neither the width nor the indentation can be changed. To lay out every file listed in tests.json, each with its flag set, run

    python3 verify.py format /absolute/path/to/narya

With `--check` it changes nothing, and fails with a short diff of each file that is not in that layout. Narya does not rewrite a file it rejects, so the expected rejections keep their own layout. Another Narya revision may lay code out differently, so `format`, like `check`, refuses one unless you pass `--any-revision`.

The Python files follow [ruff](https://docs.astral.sh/ruff/)'s linter and formatter, with the settings in ruff.toml: run `ruff check` and `ruff format`.

## Checking the current sources

    python3 verify.py check /absolute/path/to/narya

This checks every file listed in tests.json from source: one Narya process for each suite and flag set, which loads each shared import once, and one process for each expected rejection. If a group fails, its files are checked one at a time to find which. The command refuses a Narya whose `-version` names a revision other than the one in pins.json, unless you pass `--any-revision`; the report then records a compatibility run, not reference verification. It also refuses axioms and holes in the sources, `.ny` files missing from tests.json, and a file that no longer matches the upstream copy recorded for it in tests.json, such as native/tests/univalence.ny. An expected rejection passes only if its single error is the named one, in that file, with the given text, and its probe constant is not defined. The report, verification_check.json, records the compiler, the Git commit and any uncommitted changes, each file's SHA-256, and Narya's full output. Use `--suite native`, `obstruction` or `fibrancy` to check one suite.

## Replaying the archived runs

1. Obtain the pinned Narya Linux x86-64 static executable, revision 900e3a04. It was built by [upstream CI run 47229636239](https://github.com/gwaithimirdain/narya/actions/runs/47229636239), whose artifact (ID 15786391998, archive SHA-256 0007b7d132138a432dd6e3032e08503dc62287ed53ed63c1522c783a08a3b4f9) has since expired. The same release tarball, retrieved from Narya's site on 2026-12-05, is attached to this repository's [checkpoint-xv-import release](https://github.com/synthetic-research/hott/releases/tag/checkpoint-xv-import) together with Narya's source at that revision. Extract narya-900e3a0-20261203/narya from narya-900e3a0-20261203-linux-x86_64-static.tar.gz (SHA-256 1a0e91f88244fc3cfacd5a4a34aa5bf7ccf3254cb1f808192efd21f420d10479). The executable SHA-256 must match aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d. On machines other than x86-64 Linux it needs emulation.
2. From the repository root run:

       python3 verify.py replay /absolute/path/to/narya

   This reruns every case of the four archived reports with the exact executable they record, against the sources at the checkpoint-xv-import tag, which must still name commit 0209179, unpacked into a temporary directory. A case passes only if it reproduces its archived outcome: every declaration the archived log reports is defined again, an accepted file reports no errors, holes or axioms, and an expected conversion error is the single error, in the probe file itself, with the expected text. Use `--suite native`, `obstruction`, `fibrancy` or `square` for one archived report. The report goes to verification_replay.json and is written when the run stops; its `complete` and `passed` fields record whether every selected case ran and matched. The runner downloads nothing and never changes the archived reports.
3. The Agda probes have independent instructions in agda/README.md; do not interpret an unexecuted probe as a rejection.

## Continuous integration

[.github/workflows/ci.yml](.github/workflows/ci.yml) runs two jobs on every pull request and every push to main, on GitHub's x86-64 Linux runners with the pinned static executable from the checkpoint-xv-import release:

- lint: ruff's linter and formatter, and `python3 verify.py format --check`;
- check: `python3 verify.py check`, keeping its report as an artifact of the run.

The single standard CI workflow replaces the earlier duplicate reference workflow. Its manual dispatch offers an opt-in, one-day reproduction bundle containing the pinned executable and sources **only when the repository is private**. No such bundle is uploaded on routine runs or from this public repository. The existing mirrored release and its provenance are unchanged; this does not resolve public redistribution licensing questions.

On pull requests that change `verify.py`, the check job also replays the archived runs and preserves the replay report. Replay reads the sources and archived reports from the checkpoint-xv-import tag, independently of the current directory layout. It can also be run locally as described above.

## Open research obligations

These remain open, and none is being pursued while the research is suspended.

- Construct uniform one-sided lifts without assuming next-dimension full fillers. The earlier dimension-indexed observation, fresh and dependent assembly results are potential ingredients, not a proof of this target.
- Unconditional specialised higher bisimulation, bridge-fibrancy representation comparison, and universe fibrancy. Neither `ForwardObservationEta` nor `BackwardObservationEta` is proved or refuted.
- Nonmodal refutation or justified modal interpretation of the exact indexed M-type theorem.
- Independent productivity, positivity, consistency, stratified universes, and soundness of higher codatatypes. Pinned compiler acceptance is not an independent metatheory certificate.
- Execute the Cubical Agda probes, compare computational benchmarks, and establish publication novelty.

## Provenance

Exact revisions and CI identifiers are in [pins.json](pins.json). Native univalence and J declarations are derived from [Narya's pinned HOTT tests](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t). The outer equality fragment and specialised comparison signatures originate in [Shulman's fibrancy development](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689); the exact original indexed comparison is in bisim.ny. [Licence](#licence) lists the files that contain upstream code and the terms that apply to them; the rest is our standalone reconstruction. No upstream repository has been modified.

The tagged checkpoint-xv-import snapshot retains the original names and sources on which the archived reports ran. Current names follow the conventions under [Glossary](#glossary), and upstream names are retained where appropriate. The development is not a publication-priority claim.

## Licence

The repository has no licence of its own. Some of its Narya sources contain code from two upstream repositories, whose terms differ. The files below were added, and adapted where stated, on 2026-12-06.

**Narya, under GPL-3.0-or-later.** These files contain code from [Narya at the pinned revision](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb), which is distributed under the GNU General Public License, version 3 or later. They are distributed under the same licence, whose text is in [LICENSES/GPL-3.0-or-later.txt](LICENSES/GPL-3.0-or-later.txt).

| Files | Narya source | Use |
| --- | --- | --- |
| `native/tests/univalence.ny` | `test/black/hott.t/univalence.ny` | unmodified copy |
| `native/tests/J_core.ny`, `J_typal.ny`, `J_strict.ny` | `test/black/hott.t/J.ny` | declarations extracted and modified |
| `native/tests/native_beta.ny`, `native_beta_reverse.ny`, `bad_beta.ny` | `test/black/hott.t/univalence.ny` | imported; `native_beta.ny` also adapts part of it |
| `fibrancy/foundations/outer_fragment.ny`, `native/tests/outer_fragment.ny`, `obstruction/tests/outer_fragment.ny` | `test/black/hct-hott.t/bookhott.ny` | adapted from the fibrancy repository's `bookhott.ny`, whose text Narya also distributes |
| `fibrancy/foundations/bridge_equivalence.ny` | `test/black/hct-hott.t/bookhott.ny` | `Eqv` |
| `fibrancy/foundations/fibrancy_transfer.ny`, `fibrancy/comparison/abstract_forward_transfer.ny` | `test/black/hct-hott.t/hott_bookhott.ny` | `BridgeEquivInterface`, `forward_transfer` and `forward_transfer_with_bridge_equiv`, adapted |
| `fibrancy/comparison/outer_criterion.ny`, `obstruction/tests/hereditary.ny` | `lib/hott/visible.ny` | `isBisim` |

A file that imports one of these forms a combined work with it, which can be distributed only under GPL-3.0-or-later. Every Narya source here is one of these files or imports one, directly or indirectly, so each is distributed as such a combined work.

**Shulman's fibrancy repository, without a licence.** These files contain code adapted from the [fibrancy repository at df1f925](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689), which states no licence:

| Files | fibrancy source | Definitions that adapt it |
| --- | --- | --- |
| `fibrancy/foundations/fibrancy_transfer.ny` | `bisim.ny` | `FibrancyComparisonWithBridgeEquiv` |
| `obstruction/tests/indexed.ny` | `bisim.ny` | `𝕄`, `𝕄_spec`, `𝕄_spec_corr`, `corr_𝕄_spec`, `𝕄_spec_isBisim`, `IndexedBisimulationPrinciple`, `IndexedForwardLifting` |

Shorter passages of `bisim.ny`, `univ.ny` and `sfib_eq_lemmas.ny` also appear in `fibrancy/comparison/abstract_forward_transfer.ny`, `abstract_backward_transfer.ny`, `backward_transfer.ny` and `fibrancy/foundations/inverse.ny`. No licence covers this material, so this repository cannot license it, and settling its terms needs its authors' permission. Of the 171 files in `fibrancy/`, 158 import `fibrancy_transfer.ny` directly or indirectly, and 3 of the 10 in `obstruction/` import `indexed.ny`.
