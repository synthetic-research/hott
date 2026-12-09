# Mathematical results and limits

Claim-level audit, initially 8 December 2026; updated 9 December 2026. This ledger summarizes the scope of the existing evidence and points to primary declarations or reports. It does not certify new proofs. Compiler checks are reported by repository records; this audit did not execute them. The [retrospective](RETROSPECTIVE.md) preserves the owner's suspension decision.

| Claim | Status / evidence | Scope and limitation | Source |
| --- | --- | --- | --- |
| Generic forward and backward univalence transport | Reported checked, judgemental | Tested native HOTT glue constructions, not transport in the universe | [native](../native/README.md) |
| Strict generic J beta for tested derived J | Expected conversion rejection reported reproduced | Particular eliminator and compiler; typal beta is accepted; alternative J not refuted | [native](../native/README.md) |
| Indexed forward lifting implies outer partner uniqueness and inverse laws | Source inspected; historical check recorded | Raw higher bisimulation, upstream proposal with documented added hypothesis; not witness uniqueness | [indexed audit](../formalisation/INDEXED-M-TYPES.md) |
| Non-indexed strict-label tree lifting | Maps both ways with source-partner uniqueness, given backward selection with witnesses | Historical check recorded; no inverse laws or independent productivity proof | [selected_branch_criterion.ny](../obstruction/tests/selected_branch_criterion.ny) |
| Crisp indexed/forward lifting principle | Reported checked refutation | Discrete-spatial modal extension; no nonmodal sound interpretation theorem | [technical note §4](../obstruction/TECHNICAL-NOTE.md) |
| Generic projection reconstruction and section/transport lifting | Reported checked counterexamples | Specified generic principles only, not specialised comparison eta or lifts | [obstructions](../fibrancy/obstructions/); [fibrancy summary](../fibrancy/README.md) |
| Complete forward and backward fillers through dimension three | Reported checked | Particular comparison families, finite dimensions only | [retrospective §3](RETROSPECTIVE.md) |
| All-dimensional comparison fillers and bisimulation | Reported mutual derivability | Conditional, no inhabitants of either type thereby constructed | [comparison_tower.ny](../fibrancy/comparison/comparison_tower.ny) |
| ComparisonDiagonalLifts and ComparisonBisimulation | Explicit maps inspected; repository reports checked | Mutual derivability, no inverse laws and no unconditional inhabitants; target adapts upstream isBisim_isFibrant_iso | [diagonal_lifts.ny](../fibrancy/comparison/diagonal_lifts.ny) |
| Fixed-signature fibrancy interpreter | Explicit conditional construction inspected | Requires ClosedLiftPresentation including full next-fibre equivalence; not proof of existence of the input | [closed_lift_presentation.ny](../fibrancy/boundary/closed_lift_presentation.ny) |
| Dimension-uniform successor from replacement units | Reported conditional result | Units unproved; generic obstructions do not decide specialised instances | [checkpoint XXXVI](checkpoints/CHECKPOINT-XXXVI.md) |
| External marked-axis semantics and stratification | Paper argument, conditional | Native interpretation, terminality and checked level assignment outstanding | [XXXVII](checkpoints/XXXVII-MARKED-AXIS-COALGEBRA.md); [universe](checkpoints/XXXVII-STRATIFIED-UNIVERSE.md) |
| Observation machines realize full comparison | Open in investigated construction | Local certificates do not establish native realization | [XXXVIII](checkpoints/XXXVIII-GUARDED-COVERS.md) |
| Independent calculus | Paper and finite experiments | Set/groupoid-level results and restricted barriers; no general calculus | [XXXIX index](checkpoints/README.md) |
| Cubical Agda baseline | Unexecuted | No comparison conclusion from unrun probes | [Agda](../agda/README.md) |

## Central open distinctions

| Question | Assessment |
| --- | --- |
| Inhabit ComparisonDiagonalLifts? | Not established. |
| Is the criterion necessary for native HOTT computation? | Not established. |
| Are the upstream weak-fibrancy goal, local criterion and native universe computation mutually derivable? | Not established. |
| Does the upstream strong-fibrancy model compute all universe transports? | The retrospective identifies stuck axioms in its inspected construction; alternative native computation not ruled out. |
| Canonicity, normalization, decidable checking, productivity and consistent stratified universes for full HOTT? | Not established by this repository. Distinguish restricted published results from full HOTT. |
| Impossibility of the original interval-free objective? | Not established; negative results delimit specific approaches. |
| Publication novelty of local results? | Not established. The comparison predicate and target are upstream adaptations; indexed obstruction is a candidate local contribution. |

## Dependency direction

The local criterion is a sufficient internal route toward specialized bisimulation; the link from that bisimulation to a complete native computational universe is unproved. The fixed-signature interpreter consumes full relative-fibre representations, not just pointwise observations. Do not count reformulations of an open obligation as its resolution. No research direction is resumed by this inventory.

## Consolidation additions

| Result | Scope and evidence | Audit |
| --- | --- | --- |
| Fibrancy comparison signature and transfer witness | Adapts upstream isFibrant_iso and completes missing fields of isFibrant_iso_eqv using alternative relative-equivalence proof; no equivalence of chosen implementations shown | [indexed audit](../formalisation/INDEXED-M-TYPES.md) |
| Π/Σ fibrancy, bridge equivalence | Established upstream statements; alternative local proof organisation | [foundations](../formalisation/FOUNDATIONS.md), [dependent sections](../formalisation/DEPENDENT-SECTIONS.md) |
| Hereditary inhabitance and inner contraction plus fibrancy | Explicit maps both ways, no inverse laws | [foundations](../formalisation/FOUNDATIONS.md) |
| Observation retraction | observe after assemble by reflexivity; reverse eta open | [observations](../formalisation/OBSERVATIONS.md) |
| Positive marked-axis and relative decoder | Particular signatures, no general decoder | [obstructions](../formalisation/OBSTRUCTIONS.md) |
| Square univalence | Upstream square construction under supplied higher bisimulation; not arbitrary universe transport | [universes](../formalisation/UNIVERSES.md) |
| Strong universe | Upstream internal construction with four outer axioms and crisp parameters; not native computational universe | [universes](../formalisation/UNIVERSES.md) |

The complete inventory generator has not been run on a checkout. All evidence remains qualified by the pinned experimental checker and by source versus archive distinctions. No research restart is authorised.

## Current verification (9 December 2026)

CI run [48133010345](https://github.com/synthetic-research/hott/actions/runs/48133010345) at 21d046f checks 191 of 191 current manifest files as expected with pinned Narya 900e3a04; the overall run fails only the separate documentary Python lint. The Narya source tree is identical by Git blob ID to the original inventory baseline. See [verification details](../formalisation/VERIFICATION-2026-12-09.md) and the [upstream correspondence audit](../formalisation/UPSTREAM-CORRESPONDENCE.md). This is acceptance evidence, not independent soundness, positivity, productivity, or normalization.

## Native assumptions of principal conditional results

See [principal assumptions](../formalisation/PRINCIPAL-ASSUMPTIONS.md) for selected declaration-level tracing and 35-module lexical feature inventory. Ordinary outer equality and half-adjoint equivalence mathematics do not by themselves supply higher action or higher matching. Both directions use native parametric higher structure; neither is a native HOTT universe computation theorem. The pinned compiler lacks a consistent universe hierarchy and positivity/termination checks. No stratified translation, productivity proof or declaration-minimal audit established.

## Consolidation decision (9 December 2026)

[Research reassessment](REASSESSMENT.md) classifies results by independent mathematical value, provenance, evidence and relevance to the original objective. The indexed M-type result is the strongest candidate for a self-contained note, not a certified novel or publication-ready theorem. The larger comparison route remains conditional, and the necessity of its target for native computation remains unestablished. Latest audited CI [48260413094](https://github.com/synthetic-research/hott/actions/runs/48260413094) at 51cbbc2 passed both jobs; actual check log confirms 191/191 expected outcomes with pinned Narya. The old lint failure above is historical. No research resumption or publication authorised.

## Ordinary obstruction proof development (9 December 2026)

[Finite-word and indexed lifting proofs](../obstruction/ORDINARY-LIFTING.md): ordinary tree lifting is mutually derivable with a chosen factor map when the label carrier is inhabited, without a preselected relation witness. The prior selected-branch criterion follows without unchecked corecursion. Ordinary dependent indexed forward lifting follows from selected label lifts, contractions of complete backward branch-witness fibres and existence of ordinary indexed final coalgebras; no higher isBisim theorem. [Explicit presheaf counterexample](../obstruction/PRESHEAF-COUNTEREXAMPLE.md) excludes lifting for the concrete constant-index interface, with coherent terminal relative data, but not syntactic nonderivability of the full nonmodal Narya extension. Written proofs only, not independently mechanized. No novelty claim or native universe restart.

The [witness-dependent counterexample](../obstruction/ORDINARY-LIFTING.md#22-endpoint-uniqueness-does-not-suffice-in-general) also shows that ordinary endpoint uniqueness on both sides, with bijective label relations and selected branch witnesses, does not suffice for dependent indexed forward lifting: distinct witnesses can force incompatible labels at the same target child. This is a Set-level result, not a raw higher-bisimulation counterexample.

## Higher closure and semantic repair (9 December 2026)

[Higher lifting](../obstruction/HIGHER-LIFTING.md) applies the existing contr_pair_bridge lemma to a uniform full branch-witness contraction, giving closure at finite relative depths. The stronger presheaf theorem uses invertible complete branch projections, label projections with mono right lifting, and compatible finite terminal-sequence approximations; both tree projections then lift whole boundaries. Its comparison object is identified by ordinary finality. This is a written sufficient semantic repair with explicit stronger label premise, not raw higher isBisim or native universe computation. The upstream Id_𝕄_iso depends on explicit 𝕄_ext and refl_𝕄_ext axioms, now recorded. No new checked declarations or novelty claim.

## Ordered versus equivariant label lifting

[Ordered and equivariant lifting](../obstruction/ORDERED-AND-EQUIVARIANT.md): explicit natural ordered matching sections give iterated relative choices, but not mono lifting. The 2-coskeletal counterexample has an invariant all-e square boundary with exactly two fillers swapped by transposition. The quotient-boundary mono has no lift. A skeletal proof identifies quotient-boundary lifting for all permutation subgroups with all-mono lifting in classical semicartesian presheaves. This settles the stronger semantic label-premise comparison, not necessity for every higher M-type theorem or nonderivability of native isBisim. Written proof only.

## Ordered M-type preservation

[Ordered M-type preservation](../obstruction/ORDERED-M-TYPE-PRESERVATION.md) proves the stronger-in-applicability semantic result: complete branch projection isomorphisms and natural ordered label matching sections suffice for natural ordered sections of the tree projections. A marked pullback lemma handles arbitrary dependent branch domains over a distinguished representable cube; chosen relative truncation lifts assemble by recursion and finality. An infinite-stream instance separates this theorem from mono lifting. No native higher-codata construction, independent mechanization or novelty claim.

## Interpretation of the higher signature

[isBisim semantics](../obstruction/ISBISIM-SEMANTICS.md) constructs H as the final coalgebra of O × Q_G Π_h r* on the slice over small span codes. The adjunction interprets the actual shifted-input recursive field, and the finite terminal sequence proves the natural bijection with both ordered matching section families. Ordinary M-type relative-code semantics follows by dependent-function span decomposition and finite observations; coinductive extensionality is valid semantically, not derived natively. Ordered preservation now supplies an H-term for the repaired comparison; the unrestricted claim fails in this restricted signature interpretation. No full checker soundness, native syntactic nonderivability, independent mechanization or novelty claim.

## Consolidated manuscript (10 December 2026)

[Manuscript](../obstruction/MANUSCRIPT.md) collects the negative and positive results in one extensional semantic setting. [Audit](../obstruction/MANUSCRIPT-AUDIT.md) records 13,304 truncated composition checks and 22,892 finite ordered-filler naturality checks, all passed, and two swapped all-e fillers with no fixed filler. These are finite executable evidence, not independent proof checking. Explicit span realization added as a proof, not native syntax. No resumption of native universe work or novelty claim.

## Independent ordinary mechanisation (10 December 2026)

[Lean proof source](../obstruction/lean/OrdinaryLifting.lean) and a separate CI workflow added for the finite-word factorization and witness-dependent obstruction. Draft source pending actual checker evidence; no claim of machine verification at authoring. The categorical theorems and native universe work remain outside this increment.

The independent ordinary proof source passed Lean 4.19.0 at 50fa7318, [CI run 48383327527](https://github.com/synthetic-research/hott/actions/runs/48383327527); all 15 declared axiom audits clean. See [verification record](../obstruction/lean/README.md). The earlier draft status is superseded for this exact proof revision. No categorical or native universe theorem mechanized.
