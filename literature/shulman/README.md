# Michael Shulman: priority reading programme

Source inventory from [the author's publication index](https://home.sandiego.edu/~shulman/papers/index.html), inspected 8 December 2026. This is a focused reading priority, not an author-based restriction on what mathematics is relevant. Talks are primary evidence of the author's developing design, not automatically published theorem proofs. Dates are presentation dates or publication years, with arXiv identifiers retaining preprint chronology.

## First: HOTT's development

Read the 2026 synthesis first, then compare the historical presentations in chronological order. For each, record changed definitions, hypotheses, computational rules, metatheorems, open problems and the corresponding code revision where known. Do not infer that a proposal in one presentation is unchanged in a later one.

| Source | Coverage | Reading focus |
| --- | --- | --- |
| [Coinductive Universes and Higher Observational Type Theory](coinductive-universes-2026.md), 24 April 2026 | Selected slides studied | Open universe philosophy, POTT-to-HOTT construction, computational gap |
| [CMU I: Basic syntax](cmu-2022-i.md), 28 April 2022 | Selected slides studied | Observational Id, dependent correspondences, derived J |
| [CMU II: Symmetries and semicartesian cubes](cmu-2022-ii.md), 5 May 2022 | Selected slides studied | Stuck degeneracies, dimension symmetries, semantic ID structure |
| [CMU III: Univalent universes](cmu-2022-iii.md), 12 May 2022 | Selected slides studied | Right adjoint, higher coinductive universe and missing eta |
| [Towards Higher Observational Type Theory, TYPES 2022](../towards-hott-2022.md) | Extended abstract §§1–3 studied | Telescopic congruence and proof-relevant one-to-one correspondences |
| [Comparison 2022–2026](hott-evolution.md) | Initial synthesis, not proof reconstruction | Distinguish proposed rules, established fragment, semantic model and native computation |
| [An autonomous foundation, Chapman 2022](chapman-2022.md) | Selected slides studied | Philosophical and mathematical justification |
| [Internal Parametricity, without an Interval](../altenkirch-et-al-2024.md), POPL 2024 | [Technical reconstruction](../altenkirch-et-al-2024-technical.md) | Exact substrate and gluing proof skeleton |
| [From HoTT to HOTT, Chapman 2024](autonomy-2024.md) | Selected slides studied | Motivations and relationship to other HoTT foundations |
| [Towards an Implementation of HOTT](implementation-2024.md), Running HoTT 2024 | Selected slides studied | Higher evaluation and normalization architecture |
| [Higher Observational Type Theory, Texas State 2025](texas-state-2025.md) | Selected slides studied | Changes since 2022–24 |
| [An Observational Proof Assistant, ASL 2025](asl-2025.md) | Selected slides studied | Native syntax and implementation |
| [Narya documentation](https://narya.readthedocs.io/) and [fibrancy source](https://github.com/gwaithimirdain/fibrancy) | Previously audited at pinned revisions in [retrospective](../../research/RETROSPECTIVE.md) | Compare theorem statements, accepted definitions, holes, axioms and computational rules; distinguish native implementation and internal model |

## Higher coinduction and the right adjoint

- [Higher codata: rules and source comparison](higher-codata.md): live documentation, April 2026 slides, and pinned Narya declarations; distinguishes ordinary, higher-input and displayed codata.
- [The amazing right adjoint and classifier](amazing-right-adjoint.md): categorical reconstruction and the 2018 crisp-classifier theorem, with its scope and non-internalisation results.

## Second: semantic foundations

All entries below are identified for detailed reading unless a separate record states otherwise.

| Work | Why study it |
| --- | --- |
| [Univalence for inverse diagrams and homotopy canonicity](inverse-diagrams-2015.md), 2015 | Selected §§11–13 and author errata studied |
| [Reedy categories and their generalizations](https://home.sandiego.edu/~shulman/papers/index.html) | Diagram-category machinery and formalisation of the underlying combinatorics |
| [The univalence axiom for elegant Reedy presheaves](elegant-reedy-2015.md), 2015 | Selected §§2–3, 6 studied; extension and classification |
| [Univalence for inverse EI diagrams](inverse-ei-2017.md), 2017 | Selected §§3, 6–7 studied: indexed matching and gluing |
| [All (∞,1)-toposes have strict univalent universes](strict-univalent-universes-2019.md), 2019 preprint | Selected theorem/proof study: fibred structures, extension, univalence and coherence; [§§7–8 cobar follow-up](cobar-2019.md) |
| Gratzer–Shulman–Sterling, [Strict universes for Grothendieck topoi](realignment-2024.md), 2024 preprint | Selected §§1, 4–5 studied: realignment and cumulative hierarchies |
| Gratzer–Shulman–Sterling, [The directed plump ordering](directed-plump-2022.md) | §§1–3 studied; well-founded preorder with joins, not a universe hierarchy theorem |
| Lumsdaine–Shulman, [Semantics of higher inductive types](higher-inductive-types-2020.md), 2020 | Selected §§1–2, 11–12 studied: cell monads, typal initiality and stability |
| [Idempotents in intensional type theory](idempotents-2016.md), 2016 | Selected §§4–9 studied: splitting, preservation of coherence, small fully coherent type |

## Third: higher structure, identity and modalities

| Work | Why study it |
| --- | --- |
| Riehl–Shulman, [A type theory for synthetic ∞-categories](synthetic-infinity-categories-2017.md), 2017 | Selected §§1, 4–5, 8–10 and Appendix A studied (corrected v5): directed composition, covariance and dependent Yoneda |
| Kolomatskaia–Shulman, [Displayed type theory and semi-simplicial types](displayed-type-theory.md), 2025 | Selected rule/proof study of the 2024 preprint: displayed corecursor and its semantics |
| Rijke–Shulman–Spitters, [Modalities in homotopy type theory](modalities-2020.md), 2020 | Selected §§1–3: reflection, elimination, factorization and lex conditions |
| [Semantics of multimodal adjoint type theory](multimodal-adjoint-2023.md) | Selected §§4–6 studied: co-dextrification, local universes, extensional semantics; [MTT syntax and crisp induction](../multimodal-dependent-2021.md) |
| Booij–Escardó–Lumsdaine–Shulman, [Parametricity, automorphisms of the universe, and excluded middle](universe-automorphisms-2018.md) | Selected Thms.1,3–4,10–12,16,20; classical principles and equivalence naturality |
| Ahrens–Kapulkin–Shulman, [Univalent categories and the Rezk completion](rezk-completion-2015.md), 2015 | Selected §8, Thms.8.4–5,8.9; saturation and universal property |
| Ahrens–North–Shulman–Tsementzis, [A Higher Structure Identity Principle](https://arxiv.org/abs/2004.06572), 2020 (abstract surveyed); [The Univalence Principle](univalence-principle-2022.md), v3 | Selected Chs. 5–6, 16–17: indiscernibility and structural equivalence |

## Comparative notes

- [Cross-source mathematical index](../../concepts/SHULMAN.md): definitions, theorem inputs and outputs, and audit targets. This is an initial consolidation of the existing reading records, not a comprehensive theorem database.

- [Two semantic construction patterns](semantic-construction-comparison.md): what the displayed-coinduction, classifier and strict-universe theorems establish, and what they do not imply locally.

## Further context

Read [Homotopy type theory: a synthetic approach to higher equalities](https://arxiv.org/abs/1601.05035), [Homotopy type theory: the logic of space](https://arxiv.org/abs/1703.03007), and [Strange new universes: proof assistants and synthetic foundations](https://doi.org/10.1090/bull/1830) for the broader motivation. The author's work on substructural and modal logics, LNL polycategories and affine logic is relevant to the earlier interaction-based programme but not a prerequisite for the first reading sequence.

For each result, distinguish semantic existence, a specified reduction rule, a metatheorem about that rule, and a verified implementation. The [local results ledger](../../research/RESULTS.md) is not a substitute for primary-source reading. No new proof increment is authorised by this map.
