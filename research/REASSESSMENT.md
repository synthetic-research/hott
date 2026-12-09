# Research reassessment and consolidation endpoint

9 December 2026. Documentary assessment at [51cbbc2](https://github.com/synthetic-research/hott/tree/51cbbc2018a90d601dcc55f9a356cd02ed21e0f4bb7624fd4291ad9ffee6475f). This is not a numbered checkpoint, new hypothesis, proof increment, publication claim or revision of the owner's 6 December decision. The [retrospective](RETROSPECTIVE.md) and [protocol](PROTOCOL.md) remain authoritative for research status. The ranking below is an editorial recommendation for owner review.

## Objective and evidence

The objective remains computational HoTT whose identity and univalence have intrinsic computational rules, without a separately postulated interval or geometric shapes as fundamental representation of identity. A candidate may have geometric models or emergent higher shapes. Strict equality of universe identity and equivalence types, or strict beta for every eliminator, is not required by that objective. Essential tests are computing transport along equivalences and in the universe uniformly in dimension, canonicity, decidable checking, nontruncated higher identity and consistent universe hierarchy.

| Requirement | Evidence from our development |
| --- | --- |
| Element transport along equivalence | Reproduced existing native HOTT glue computation, not a new univalence construction |
| Universe transport in every dimension | Not obtained; local comparison criterion is not proved necessary or sufficient for native computation |
| Canonicity and decidable checking | No general theorem for HOTT; restricted POTT and cubical literature results are distinct |
| Higher identity | Candidate syntax and finite higher constructions, not full soundness/metatheory |
| Consistent universe hierarchy | Not obtained; pinned implementation has Type:Type |
| Intrinsic identity without separately postulated geometry | Candidate HOTT meets the intended design motivation; objective remains open |

[CI run 48260413094](https://github.com/synthetic-research/hott/actions/runs/48260413094) on the audited revision passed lint and check. Actual check log reports 191/191 expected outcomes, including 180 expected acceptances and 11 expected rejections, with pinned executable SHA256 checks. All 191 Narya source blob IDs matched the original inventory baseline in the preceding audit; documentary edits have not changed those sources. The principal 35-module import graph and selected ambient-rule dependencies have been audited; the full 191-module static graph, declaration-minimal logical dependencies, positivity, productivity, stratification and independent soundness have not. See [verification](../formalisation/VERIFICATION-2026-12-09.md) and [assumptions](../formalisation/PRINCIPAL-ASSUMPTIONS.md).

## 1. Independently intelligible mathematical results

Here independent value means a statement has a motivation and conclusion that can be understood without assuming that ComparisonDiagonalLifts solves native HOTT. It does not mean independent kernel validation, novelty or a proof in a consistent formal calculus.

### Indexed M-type obstruction — first candidate for a standalone note

[Technical note](../obstruction/TECHNICAL-NOTE.md), [source audit](../formalisation/INDEXED-M-TYPES.md), [selected branch criterion](../obstruction/tests/selected_branch_criterion.ny).

For R:B→C→Type, trees have common strict label type B, and a comparison must compare children at ALL related b,c,r, not just chosen partners. Given s:C→B with witnesses λ(c):R(s(c),c), forward lifting of every Tree(B,B) to Tree(B,C) is mutually derivable with uniqueness of the source partner (outer equality). Necessity uses a tree whose child at b exposes label b; a single target child at c cannot expose two unequal labels. Sufficiency reindexes by s and casts the child comparison along the uniqueness path. The elementary necessity argument is finite-observation mathematics and can be stated without higher parametricity. Sufficiency uses corecursion and needs a sound productivity argument in a suitable formal setting. No witness uniqueness, equivalence of proof types, or sufficiency for the full dependent indexed proposal follows.

The application to Shulman's pinned higher indexed proposal is the distinctive candidate: constant indices/transitions and strict label equality yield the above obstruction even from the forward-only half of the proposed bisimulation. Reversing a raw higher bisimulation gives target uniqueness, and the selected transport maps are quasi-inverses up to outer equality. The local signature adds an index-bisimulation premise commented out upstream, so the upstream proposed principle implies the local one. The actual proposal was unfinished, not a published theorem being disproved.

The checked crisp counterexample uses K=Sharp Bool with terminal bridge fibres and two separated crisp points, in discrete-spatial modal mode. It yields (crisp IndexedForwardLifting)→Empty. It is NOT a nonmodal refutation or a general obstruction to M-types, HOTT or universe fibrancy. The semantic idea of a codiscrete object has a straightforward presheaf description, but a sound interpretation of the required higher-codata/modal fragment is missing. Do not infer this from the published POTT model of a restricted calculus.

Publication readiness: strongest candidate, not ready for external theorem claim. Before publication: exact upstream attribution and related-work search, independent statement/proof of the ordinary tree criterion, explicit admissible higher/modal semantics or clearly qualified experimental result, independent positivity/productivity and appropriate size assignment, clean statement of what the added premise entails. The elementary relational fact and standard reindexing are not novelty claims. No external communication or new work is authorised by this assessment.

### Generic boundary and observation counterexamples

[Counterexample ledger](../formalisation/OBSTRUCTIONS.md) records separate examples: forgetting transverse higher fields, uniform outer injectivity, arbitrary section lifting, fixed-endpoint transport, depth-two extension from lower fillers, unital replacement and certificate realisation. These have independent diagnostic value for interface design. Some examples use only ordinary lifts, not recursive fibrancy; others exploit native higher codata and Gel. They are not all one theorem, and none refutes the specialised comparison families. Preserve the exact failed premise and witness. A short coherent note could eventually select the strongest examples, but novelty and independent soundness are not established. Do not expand this into a catalogue of every failed research attempt.

### Generic positive machinery

[Principal results](../formalisation/PRINCIPAL-RESULTS.md), [dependent sections](../formalisation/DEPENDENT-SECTIONS.md), [observations](../formalisation/OBSERVATIONS.md). The fixed-signature interpreter consumes chosen one-sided lifts and a full equivalence of each next relative fibre with a represented fibre. Compatible-section constructions retain complete observation/witness pairs and their coherence. Hereditary inhabitance and inner contraction plus fibrancy have maps in both directions. Observation assembly is a retraction in one direction, not reverse eta. These constructions are meaningful independently as conditional results about a higher parametric substrate. They are not generic existence proofs; their main utility is reusable internal mathematics and precise interfaces. Ordinary path algebra and equivalence manipulations are standard. Portability and originality of the higher machinery remain unestablished.

## 2. Results whose foundational significance is conditional on the abandoned route

The large comparison development adapts upstream isFibrant_iso and the unfinished isFibrant_iso_eqv/isBisim_isFibrant_iso. It completes a transfer-comparison construction (with a different relative equivalence implementation), and develops specialised finite fillers and mutual maps between several all-dimensional criteria. It does not complete the later upstream correspondence replacement Br_isFibrant_corr/Br_Br_isFibrant. See [provenance](../formalisation/INDEXED-M-TYPES.md) and [upstream audit](../formalisation/UPSTREAM-CORRESPONDENCE.md).

ComparisonDiagonalLifts ↔ ComparisonBisimulation is a pair of maps, not an equivalence of witnesses. Neither side is inhabited unconditionally. AllFillers, diagonal lifts and the realisation interface reformulate the obligation; do not count them as separate solutions or evidence of convergence. Finite fillers and reduction to two unproved unit laws provide limited positive information. The connection to computation in a native univalent universe has not been proved in either direction. The number of modules and definitions is irrelevant to this gap.

Preserve source and conditional statements; keep ComparisonDiagonalLifts paused. Do not run another comparison reformulation, another finite-dimension filler or another proposed replacement unit merely because it is tractable. The upstream strong-fibrancy universe uses assumptions in the outer layer; it does not by itself provide the missing native computation and is not excluded for all possible interpretations by our diagonal-outer model.

## 3. External and independent-calculus investigations

The XXXVII external marked-axis semantics and paper stratification rely on identification with native codata that was not established. XXXVIII certificate checks do not realise native fillers. Their scripts and notes are evidence for restricted constructions, not alternative kernels.

Three precise semantic limitations from XXXIX should survive as design lessons:

- [XXXIX-C](checkpoints/XXXIX-PATH-COALGEBRA.md): for the cofree observation construction given by products of iterates of a right adjoint, n-truncated local data yield n-truncated result. Arbitrary request depth does not generate arbitrary homotopy. This follows from standard adjunction/truncation facts; it does not preclude homotopy-generating operations or a different identity construction.
- [XXXIX-J](checkpoints/XXXIX-PRESENTATION-PATHS.md): the space of final structures on a specified carrier Z, under the stated coherent hypotheses, is equivalent to Aut(Z). The forgetful map from the contractible core of final coalgebras cannot have a coherent section on a noncontractible equivalence component. This obstructs a natural invariant choice of final presentation, not existence of individual presentations or univalent structured universes.
- [XXXIX-L](checkpoints/XXXIX-LOCAL-SYSTEMS.md): over the given raw semicartesian Set-presheaf contexts, a closed restriction-invertible universe is naturally constant (terminal observation object). Its restriction-invertible decoding cannot classify the two-point local system with swap monodromy over the raw circle. This is a specific classifier obstruction, not a general prohibition of local-system universes in spaces/groupoids or Kan fibrancy.

These arguments are meaningful apart from the native comparison criterion; they are paper-level derivations and restricted executable calibrations, not independently mechanized new general results. Preserve them as explanatory constraints rather than separate publication claims or reasons to restart.

## 4. What the literature has changed

The [coverage index](../literature/COVERAGE.md) now gives substantial initial coverage of HOTT/POTT, observational equality, cubical computation, parametricity, semantic fibrancy, coherence and the supplementary globular, universe-level and interaction tracks. It is not comprehensive source mastery or a novelty search. The evidence changes the assessment of the research method:

- HOTT is a developed candidate; the inspected literature does not supply its full native computational metatheory. Prior upstream strong and square constructions were missed; local goals must not be confused with upstream goals.
- Cubical computation supplies demanding baselines under a different primitive design. Ordinary HoTT homotopy canonicity and semantic univalence do not imply native reduction.
- Strict globular categorical syntax computes coherence for its specialised operations; that is not a full dependent universe calculus.
- Universe level algebra and constraint decision procedures can be studied independently of higher identity; their existence does not stratify this development.
- Interaction, realizability and observation give computational meaning and tests of equality, but the inspected constructions do not derive untruncated computational dependent identity from interaction alone. The original transcendental syntax project has not been completely re-audited here.

An important methodological correction is to use the objective as a test of a proposed completed theory rather than force every mathematical idea into the previous comparison obligation. No published result inspected in the collection meets every essential requirement simultaneously. This is a coverage-limited conclusion, not an impossibility result.

## 5. Recommended disposition

| Material | Recommendation |
| --- | --- |
| Indexed M-type obstruction | Preserve as highest priority candidate for a tightly scoped standalone mathematical note; no immediate submission |
| Generic obstructions and reusable conditional constructions | Preserve with exact scope; optional later consolidation into coherent lemmas rather than a collection of failed attempts |
| ComparisonDiagonalLifts / native weak universe route | Keep suspended; preserve as conditional research record |
| XXXVII–XXXIX | Preserve semantic arguments and negative design lessons; do not claim a new calculus |
| Native tests, source provenance, inventory, literature | Preserve as verification and reference infrastructure |
| Practical prover/editor decisions | Separate from this research; no dependency on its success |

The documentary consolidation is sufficient for owner review of draft PR #14, with explicit outstanding evidence tasks. It is not a declaration of mathematical completeness. No proof source moves, fresh kernel experiment, new literature search, publication or contact with upstream performed in this pass. Earlier literature records retain their stated limits. Complete static inventory, transitive declaration assumptions and soundness remain open; do not mask them by green CI.

Recommended stop: no automatic next reading track or proof increment. The next decision belongs to the owner: review the documentation as a record, or explicitly approve a bounded task (e.g. independent validation of the indexed obstruction). Resumption of formal research requires the concrete mechanism, theorem or counterexample advancing the original objective specified in the retrospective. An independent note might be worthwhile without satisfying that threshold, but it would not resume the foundational programme. No recommendation to merge or publish without review of the documentary changes.

## Owner-requested proof follow-up

The independent indexed obstruction has received a bounded written-proof development: [ordinary lifting](../obstruction/ORDINARY-LIFTING.md) and [presheaf counterexample](../obstruction/PRESHEAF-COUNTEREXAMPLE.md). The ordinary proof removes dependence on unchecked coinduction for the tree criterion; the dependent sufficient condition retains the full branch witness and is proved via finality, not higher comatches. The semantic counterexample is explicit for the stated interface but does not provide soundness of the complete nonmodal syntax. No new Narya declarations or publication claim. Native universe work remains suspended.
