# Cross-source mathematical index: Shulman's research programme

Initial consolidation, 8 December 2026 JST. This is a navigation and evidence index over the repository's selected-section literature records, not an independent verification of those records. Follow each link for version, precise reading scope and outstanding proof work. Keep source-specific terminology. Theorems are published/preprint results under their source hypotheses; presentation claims and local checker observations are separate evidence classes.

## Concepts

| Concept | Precise distinctions | Reading records |
| --- | --- | --- |
| Identity | Book Id, outer eq, raw Br, fibrant identity, structural indiscernibility, directed iso | [HOTT evolution](../literature/shulman/hott-evolution.md), [higher codata](../literature/shulman/higher-codata.md), [structural identity](../literature/shulman/univalence-principle-2022.md), [directed types](../literature/shulman/synthetic-infinity-categories-2017.md) |
| Parametricity | Unary display vs binary span/bridge; local and global operations; symmetry | [POTT](../literature/altenkirch-et-al-2024-technical.md), [dTT](../literature/shulman/displayed-type-theory.md) |
| Adjunction | Reflection unit, slice right adjoint, crisp/discrete contexts; not interchangeable | [right adjoint](../literature/shulman/amazing-right-adjoint.md), [modalities](../literature/shulman/modalities-2020.md) |
| Fibrancy | Relative matching maps, injective diagram fibrancy, Kan operations, chosen higher witnesses | [inverse diagrams](../literature/shulman/inverse-diagrams-2015.md), [cobar](../literature/shulman/cobar-2019.md), [higher codata](../literature/shulman/higher-codata.md) |
| Universe | Classification, closure, realignment, fibrancy, univalence, cumulative codes, native transport | [strict universes](../literature/shulman/strict-univalent-universes-2019.md), [realignment](../literature/shulman/realignment-2024.md), [coinductive universes](../literature/shulman/coinductive-universes-2026.md) |
| Coherence | Chosen data vs mere existence; rectification; terminal coalgebras; splitting and witness recovery | [idempotents](../literature/shulman/idempotents-2016.md), [dTT](../literature/shulman/displayed-type-theory.md), [cobar](../literature/shulman/cobar-2019.md) |
| Elimination | Typal initiality, modal elimination, directed Yoneda, derived J | [HIT](../literature/shulman/higher-inductive-types-2020.md), [modalities](../literature/shulman/modalities-2020.md), [directed types](../literature/shulman/synthetic-infinity-categories-2017.md), [higher codata](../literature/shulman/higher-codata.md) |
| Metatheory | Semantic existence, strict substitution, homotopy canonicity, judgemental canonicity, normalization, decidability | [inverse diagrams](../literature/shulman/inverse-diagrams-2015.md), [POTT](../literature/altenkirch-et-al-2024-technical.md), [strict universes](../literature/shulman/strict-univalent-universes-2019.md) |

## Theorem index (selected)

| Source/result | Inputs/hypotheses (abbreviated; consult source) | Output, not an extrapolation |
| --- | --- | --- |
| Inverse diagrams Thms. 11.11, 11.19, 11.21 | Type-theoretic fibration category, admissible inverse diagrams/universe limits | Reedy fibration category and inherited univalent universes |
| Inverse diagrams Thms. 13.7, 13.12 | Restricted 0/1-truncated theories, NNO and specified universes | Homotopy canonicity of numbers |
| Elegant Reedy Thm. 6.4 | Elegant Reedy shape, simplicial presheaf model, size | Semantic univalent universes |
| Inverse EI Thm. 7.10 | Fibrant admissible internal inverse shape, funext | Diagram models with inherited univalence |
| Idempotents Thm. 5.3, Cor. 7.5 | Quasi-idempotence and funext; counterexample further assumptions | Splitting exists; chosen coherence need not survive reconstruction |
| HIT Cor. 12.15 | Excellent model category, cell monads with parameters | Strictly stable typal initial algebras |
| Synthetic ∞-categories Thms. 5.5, 9.5 | Shape theory, Segal condition; covariant family for Yoneda | Composition criterion and directed dependent Yoneda |
| Internal universes (Licata et al.) Thm. 5.2 | Crisp global right adjoint and specified axioms | Classifier, not classifier fibrancy or univalence |
| Strict univalent universes Thms. 5.22, 11.1–2 | Model-topos hypotheses, representability, acyclicity, invariance, size | Fibrant univalent classifier and semantic model/coherence |
| Cobar Thm. 8.22 | Specified enriched adjunction and model hypotheses | Pointwise fibrancy plus relative cobar retraction characterizes injective fibrancy |
| Modalities Thms. 1.32, 1.34, 3.11 | Reflective subuniverse; Σ-closure; accessibility for universe criterion | Dependent elimination, stable factorization, lex/modal-universe criterion |
| Univalence principle Thm. 17.11 | Same finite-height functorial signature, both structures locally and recursively univalent | Identity of structures equivalent to structured equivalence |
| Internal parametricity Thm. 5.4 | Paper's span calculus and gluing model | Judgemental Boolean canonicity in local/global syntax |
| dTT v2 Thm. 4.45 | Copointed functor, fibrational gap maps, inverse limit preservation/existence | Terminal copointed coalgebra |
| Strict universes for Grothendieck topoi Cor. 4.4.3 | Grothendieck 1-topos, cardinal hypotheses | Realigned cumulative semantic universes |

These are not edges in a single dependency proof. In particular none establishes native computational univalence for unrestricted HOTT.

## Source-to-local audit targets

| Local subject | Relevant source record | Audit question |
| --- | --- | --- |
| Outer identity, equivalence and contraction | [higher codata](../literature/shulman/higher-codata.md) | Identify source-equivalent declarations and local adaptations; name equality used |
| isFibrant and transfer | [higher codata](../literature/shulman/higher-codata.md) | Already identified reproduction/adaptation; audit exact proof dependencies |
| Boundary tower and closed presentation | [dTT](../literature/shulman/displayed-type-theory.md), [Reedy](../literature/shulman/inverse-diagrams-2015.md) | Record actual restriction maps, predicates and interpretation; no assumed equivalence to semantic tower |
| Comparison and diagonal lifts | [idempotents](../literature/shulman/idempotents-2016.md), [strict universes](../literature/shulman/strict-univalent-universes-2019.md) | Distinguish existence, retention of given witnesses, and uniformity; no implication to classifier axioms assumed |
| Modal obstruction | [modalities](../literature/shulman/modalities-2020.md), [right adjoint](../literature/shulman/amazing-right-adjoint.md) | Name exact modal assumptions; distinguish context restriction from reflective subuniverse |
| Native probes | [POTT](../literature/altenkirch-et-al-2024-technical.md), [HOTT evolution](../literature/shulman/hott-evolution.md) | Separate exact acceptance/rejection from metatheorems; identify pinned source |

## Next consolidation

Regenerate the import graph, then assign declaration-level provenance with explicit source links, assumptions, theorem statements and test evidence. Do not count a source as formalised merely because an analogous local definition exists. Consider source-faithful reconstruction of small standalone results only after the owner approves a bounded mathematical increment. Remaining literature gaps include multimodal semantics, Rezk completion, universe-level ordering, the remainder of the papers above, and non-Shulman approaches in the [general reading queue](../literature/README.md). No research restart or new mathematical claim is authorised by this document.

## Multimodal and level-ordering results (9 December 2026)

| Source | Hypothesis | Output |
| --- | --- | --- |
| [MTT](../literature/multimodal-dependent-2021.md), Thms. 10.4–5 | Adjunction mode theory | Preservation of Boolean and identity types by left adjoint modality, via crisp induction |
| [MATT](../literature/shulman/multimodal-adjoint-2023.md), Lemma 4.9, Thm. 6.3 | Small mode theory, limit preservation, LCC, indicated right adjoints | Context locks in enlarged diagram and extensional MATT model |
| [Directed plump ordering](../literature/shulman/directed-plump-2022.md), (3*4–5) | W-types, coproduct-closed container or list completion | Well-founded strict order compatible with preorder and nonempty finite joins |

Neither MTT nor MATT establishes the forward interpretation of the local nonmodal higher-codata calculus into Narya's modal extension. The directed plump ordering supplies level-order structure, not stratified HOTT syntax or decidable conversion. These are independent mathematical subjects.

## Observational equality and normalization

See [comparison of observational identity theories](../literature/observational-equality-comparison.md). The TYPES 2022 proposal defines universe identities by proof-relevant one-to-one correspondences, not the structural code equality of OTT/TTobs. Gratzer's journal version (2026) Thms.6.4–5 and 6.7, Cor.6.6, 6.8–11 establish normalization and its consequences for the specified MTT calculus, with decidable mode theory required for decidable type checking. These do not prove normalization for full HOTT.
