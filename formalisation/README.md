# Formalisation map

This is a navigation layer, not a physical migration. Snapshot: [23a49eb33af5](https://github.com/synthetic-research/hott/tree/23a49eb33af549a73ba7a787748f8f684e492129cce94215b0a87903d1f84174). No checked source is renamed or removed. Preserve historical checkpoints and replay paths. See [manifest inventory](INVENTORY.md), [mathematical results](../research/RESULTS.md) and [literature](../literature/README.md).

## Mathematical ownership

| Existing development | Responsibility | Evidence boundary |
| --- | --- | --- |
| [native](../native/README.md) | Upstream native HOTT computation and conversion probes | Pinned compiler acceptance/rejection, not a general metatheory |
| [obstruction](../obstruction/TECHNICAL-NOTE.md) | Indexed M-type comparison and modal counterexample | Specific proposed signature; crisp modal refutation, not nonmodal impossibility |
| [fibrancy/foundations](../fibrancy/foundations/) | Outer/inner equality, equivalence, contraction, transfer | Narya mathematical infrastructure |
| [fibrancy/boundary](../fibrancy/boundary/) | Relative boundary, hereditary inhabitance, sections, fixed-signature interpretation | Generic and conditional constructions |
| [fibrancy/comparison](../fibrancy/comparison/) | Specialised comparison families and their criteria | Conditional reductions, not unconditional universe fibrancy |
| [fibrancy/examples](../fibrancy/examples/) | Explicit fillers and computational calibrations | Finite-dimensional examples |
| [fibrancy/obstructions](../fibrancy/obstructions/) | Counterexamples to precise generic principles | Do not extend refutation to specialised families without proof |
| [fibrancy/tests](../fibrancy/tests/) | Conversion and regression probes | Expected outcomes in manifest, not independent proofs of impossibility |
| [agda](../agda/README.md) | Baseline Cubical Agda probes | Prepared, not executed in repository records |
| [checkpoint scripts](../research/checkpoints/README.md) | External constructions, finite experiments and historical record | Not Narya proofs |

The central reading path is in [fibrancy/README.md](../fibrancy/README.md). Its [dependency audit](../fibrancy/DEPENDENCIES.md) records an earlier 35-module closure; do not treat historical counts as a fresh audit. The actual entry point imports the foundations, boundary tower/representation, comparison tower and tower lifts. The next consolidation task is to regenerate the complete current import graph and identify stable public mathematical declarations versus auxiliary proof modules; reachability is not logical necessity. There is no reason to delete an alternative merely because it is not in the principal closure.

## Current verification inventory

| Suite | Expected accept | Expected reject | Total |
| --- | ---: | ---: | ---: |
| native | 8 | 2 | 10 |
| obstruction | 9 | 1 | 10 |
| fibrancy | 163 | 8 | 171 |

Counts are from tests.json, not executed checks or counts of theorems. The tree/manifest reconciliation finds 0 unregistered Narya source paths and 0 manifest paths absent from the tree. All tracked .ny paths reconcile with the manifest. Three Agda files are outside this manifest. The pinned verification command remains unchanged.

## Source provenance (initial declaration-level comparison)

The [higher-codata reading record](../literature/shulman/higher-codata.md) compares our five-field `isFibrant` declaration and `forward_transfer` with the pinned upstream `isfibrant.ny` and `hott_bookhott.ny`. The first is a reproduction of the upstream signature; the second follows the upstream `𝕗eqv` construction. `FibrancyComparison` adapts Shulman's `isFibrant_iso`; the fixed-signature presentation/interpreter is a separate local construction, with novelty unestablished. No theorem has been rechecked or source moved in this audit.

## Literature-to-formalisation crosswalk

See [the Shulman concept and theorem index](../concepts/SHULMAN.md) for the initial distinctions and audit targets. Source-faithful mathematical reconstructions, local adaptations, derived conditional claims and implementation probes must be distinguished. No migration or new proof increment is authorised by this index. The complete import graph and declaration-level provenance audit are still outstanding.

## Principal declaration audit

[Principal results](PRINCIPAL-RESULTS.md) traces the actual maps from diagonal lifts to bisimulation and back, distinguishing generic mathematical constructions, specialised local results, source adaptations and open inputs. The [static inventory generator](audit_sources.py) is provided to regenerate module imports and lexical declaration names at a specified Git revision. Full execution remains outstanding: bulk connector retrieval exceeded its call limit. The historical 35-module closure has not been promoted to a fresh result. No proof files changed.

## Foundational declaration provenance

[Foundations audit](FOUNDATIONS.md) compares all eight foundational modules against the pinned Narya Book-HoTT/HOTT sources, with a declaration-group inventory, exact mathematical assumptions, and the alternative proof of `Id_eqv`. The audit distinguishes inductive outer `eq` from conversion and from inner `Br`. No fresh compiler run or exhaustive novelty search was performed. The full static import-graph execution and transitive axiom audit remain outstanding.

## Dependent sections and type-former provenance

[Dependent sections audit](DEPENDENT-SECTIONS.md) compares the local Π/Σ fibrancy constructions with pinned upstream `𝕗Π` and `𝕗Σ`, and traces ordinary/weak compatible sections, hereditary slices, and the generic section lift. The closure statements reproduce established mathematics; the fixed-state interpreters are alternative proof architectures. Local comparison-specific results have no identified exact upstream counterpart in the passages inspected; novelty remains unestablished. No fresh checker run or proof-source changes.

## Observation and obstruction audit

[Observations and reconstruction](OBSERVATIONS.md) distinguishes full one-step fillers, projected successors, the proved observation retraction, the unresolved reverse eta laws and recursive observational equality. [Counterexample ledger](OBSTRUCTIONS.md) records eight inspected generic obstruction modules and exact non-implications, including section lifting, fixed-endpoint transport and symbolic certificates. These are source-level audits, not fresh verification or a refutation of specialised comparison fibrancy. No proof sources changed.

## Remaining obstruction probes and upstream universes

The [counterexample ledger](OBSTRUCTIONS.md) now covers all 13 modules of fibrancy/obstructions, separating positive marked-axis probes from refutations. [Native and internal universe audit](UNIVERSES.md) separates archived native conversion tests, the unfinished weak universe, the strong universe under axioms, and our conditional comparison mathematics. The separate indexed M-type suite is audited in [Indexed M-types](INDEXED-M-TYPES.md). No fresh executions or proof changes.


## Provenance correction (9 December 2026)

Direct comparison with [bisim.ny, lines 839–877](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L839-L877) identifies isFibrant_iso as the upstream counterpart of FibrancyComparisonWithBridgeEquiv instantiated with Id_eqv, isFibrant_iso_eqv as the unfinished counterpart of forward_comparison, and isBisim_isFibrant_iso as the unfinished counterpart of ComparisonBisimulation. The five fields match modulo notation, the explicit relative-equivalence parameter, and its chosen implementation. The local forward comparison completes the missing lift/path-algebra fields; its first transport clause and recursive structure follow upstream. Equality/equivalence of the predicates instantiated with distinct relative equivalence proofs has not been established. This supersedes the earlier limited-source classification of the predicate as local. The specialised supporting constructions and conditional reductions still require separate provenance and novelty audits. See [comparison and indexed M-type audit](INDEXED-M-TYPES.md).

## Inventory status

All ten separate obstruction modules inspected. The full Git checkout could not be obtained in this session (DNS resolution of github.com failed in the execution runtime); the connected source API remains accessible but earlier bulk retrieval exceeded call limits. No full static graph or fresh checker run is claimed. See the updated [result ledger](../research/RESULTS.md).

## Literature coverage checkpoint

See [coverage and remaining work](../literature/COVERAGE.md). The full static import graph, current-manifest checker run, transitive declaration assumptions and independent metatheory remain outstanding. This documentation branch does not remove or reorganize proof sources. It does not certify every theorem. No speculative increment authorized.

## Current CI and principal source closure (9 December 2026)

[Verification audit](VERIFICATION-2026-12-09.md) records the actual successful check job in CI run 48133010345 (191/191 expected outcomes, pinned Narya), identical Narya source blob IDs to the original inventory baseline, and the freshly retrieved 35-module principal lexical import graph. Overall CI was red due to Python lint of the documentary inventory script, not proof failure; the reported Ruff violations are addressed in this commit, pending CI confirmation. Full repository-wide static inventory and independent metatheory remain outstanding. [Upstream correspondence comparison](UPSTREAM-CORRESPONDENCE.md) audits the remaining incomplete proposal. No proof-source changes.

## Native assumptions audit (9 December 2026)

[Principal assumptions](PRINCIPAL-ASSUMPTIONS.md) traces the ambient rules through selected declarations in both directions of the principal result, and records a lexical feature scan of all 35 principal modules. This is not a compiler-generated minimal declaration graph or an independent soundness theorem. All 35 are checked in parametric mode, not native HOTT. No explicit holes/axioms or named strong-fibrancy axioms were found. The pinned Narya documentation explicitly states the inconsistency of Type:Type and missing positivity and termination checks. The main route has no identified use of the optional observation-eta hypotheses; the imported nested-corecursion alternatives remain conditional and unaudited for productivity. The verification job on daaef16 again passed 191/191; only Ruff format remained failing, addressed by the exact logged diff in this update.

## Consolidation endpoint

[Research reassessment](../research/REASSESSMENT.md) distinguishes independently useful mathematical arguments from conditional progress towards native HOTT. Current CI at 51cbbc2 passed lint and all 191 expected Narya outcomes (run 48260413094); prior red lint is historical. The full repository lexical inventory and independent semantic, productivity and universe-size verification remain open. This documentation is not a certification or a resumption of proof development.
