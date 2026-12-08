# Literature

This index is a map of the evidence, not a claim that the listed literature has been mastered. Read beyond the current candidate theory. Existing [exploratory notes](../research/READING.md) remain intact. See [the mathematical inventory](../research/RESULTS.md) and [formalisation map](../formalisation/README.md).

## Recording rules

Record primary source and version; exact sections inspected; primitives and judgement forms; mathematical claims with hypotheses; proof mechanism; limits and open problems; dependencies; links to any actual formalisation. Separate author claims, our reconstruction and conjecture. Do not infer global impossibility from an unsuccessful construction. Do not infer computation from a model or compiler acceptance.

Reading coverage and proof evidence are independent. Reading status is identified, surveyed (abstract/introduction), studied (named mathematical sections), reconstructed (argument reproduced), or formalised (named checked result). A status applies to the specified result or section, never automatically to the whole publication. Prior citations are evidence of a reference, not proof of reading. Record negative results with their precise domain. A new paper need not yield an application to HOTT.

## Current reading priority: Shulman's research programme

The owner's priority is to study more of Michael Shulman's work. Start with the [Shulman source map](shulman/README.md): the 2026 synthesis, the chronological HOTT presentations, and the surrounding work on univalent universes, diagram semantics, higher inductive types, modalities and higher structure identity. Other strands remain in the queue; this is a priority for reading, not a decision to adopt HOTT or resume formal research.

## Initial primary-source records

| Source | Coverage of this audit | Concepts |
| --- | --- | --- |
| [Altenkirch–Kaposi, TYPES 2015 (published 2018)](altenkirch-kaposi-2018.md) | Studied selected §§1–3 and Appendix A | Emergent geometry, parametricity, univalence |
| [Altenkirch–Chamoun–Kaposi–Shulman, POPL 2024](altenkirch-et-al-2024.md) | Studied selected §§1–6; [technical reconstruction](altenkirch-et-al-2024-technical.md), not complete proof audit | Parametricity, canonicity, fibrancy |
| [Shulman, coinductive universes (April 2026)](shulman/coinductive-universes-2026.md) | Studied selected slides 11–20, 24–29, 31–42 | Open universes, higher coinduction, fibrancy |
| [Shulman, implementation of HOTT (2024)](shulman/implementation-2024.md) | Studied slides 18–26 | Higher substitution, evaluation, cubical enrichment |
| [Bocquet, strict Rezk completions](bocquet-2023.md) | Selected §§5–6 studied (v2) | Homotopy canonicity, coherence |

## Technical follow-up

- [Higher coinduction and pinned Narya sources](shulman/higher-codata.md).
- [Amazing right adjoints and the 2018 classifier construction](shulman/amazing-right-adjoint.md).

## Reading queue (not a research mandate)

| Area | Primary sources to examine | Question to clarify |
| --- | --- | --- |
| Intensional identity | [HoTT book](https://homotopytypetheory.org/book/), §§1.12, 2.1, 2.10, 4 | J, transport, equivalence and univalence; strict vs typal computation |
| Observational equality | [Altenkirch–McBride–Swierstra 2007](observational-equality-2007.md); [Pujet–Tabareau 2022](ttobs-2022.md); [Towards HOTT, TYPES 2022](towards-hott-2022.md) | Which equality and transport rules are primitive? |
| Pre-cubical computation | [Licata–Harper 2012](licata-harper-2012.md) | Scope of Boolean canonicity and dimension restriction |
| Parametricity | POPL 2024 §§2–5; [Multimodal Dependent Type Theory](multimodal-dependent-2021.md); [Normalization for Multimodal Type Theory](normalization-mtt-2026.md) | Local/global syntax, gluing, modality-indexed normalization |
| HOTT | [Pinned Narya](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb); [pinned fibrancy](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689); [retrospective](../research/RETROSPECTIVE.md) | Exact native rules versus internal interpretations; weak versus strong fibrancy |
| Cubical computation | [CCHM](cchm-2018.md), [Huber](huber-canonicity-2019.md), [Sterling–Angiuli](cubical-normalization-2021.md), [Computational higher type theory III](chtt-iii-2017.md) | Which rules are essential to computation and normalization? Track variants separately. |
| Geometry and models | [Equivariant cartesian cubical sets](https://arxiv.org/abs/2406.18497); simplicial models and algebraic fibrations (bibliography to develop) | Semantic fibrancy versus syntactic computation |
| Universes and coherence | [Lumsdaine–Warren](https://arxiv.org/abs/1411.1736), [Shulman](https://arxiv.org/abs/1904.07004), [Bocquet](https://arxiv.org/abs/2311.05849) | Stable substitution, classifiers, strictification, saturation |
| Globular coherence | [CaTT](https://arxiv.org/abs/1706.02866), [Types Are Internal ∞-Groupoids](https://arxiv.org/abs/2105.00024), [Strictly Unital ∞-Categories](https://arxiv.org/abs/2007.08307) | Explicit higher coherence; distinction between coherence syntax and computational univalence |
| Realizability and interaction | [Earlier transcendental syntax research](https://github.com/synthetic-research/transcendental-syntax); primary bibliography to develop | What logical structure is reconstructed from computation, and what is assumed? |

The queue is not exhaustive, and is not an instruction to pursue a candidate calculus. Expand through primary-source bibliographies and record coverage. Do not mark a row as read merely because it appears here.

## Multimodal and level-ordering follow-up

- [MTT syntax and crisp induction](multimodal-dependent-2021.md): selected §2, §10.5; not a Narya interpretation.
- [MATT semantics](shulman/multimodal-adjoint-2023.md): selected §§4–6; extensional models.
- [Directed plump ordering](shulman/directed-plump-2022.md): §§1–3, paper proof and partial Agda evidence; not a universe formation or conversion theorem.

## Observational identity and normalization (9 December 2026)

[Comparison of observational equality and HOTT](observational-equality-comparison.md) separates structural proof-irrelevant equality, proof-relevant observational identity and metatheoretic normalization. Next: Pujet–Tabareau 2023 impredicative equality, 2024 ESOP and 2025 TOPLAS observational CIC, Altenkirch–Kaposi TYPES 2015 full paper, Licata–Harper 2012. No new proof increment.

## Further computational identity reading

- [Impredicative observational equality (2023)](impredicative-observational-2023.md): selected §§2–6; proof-irrelevant impredicativity versus computational strength.
- [Observational equality meets CIC (2025)](observational-cic-2025.md): selected §§2,4–7; strict cast conversion and indexed induction. Earlier ESOP version identified but not separately audited.
- [Interval-free cubical syntax (2018)](altenkirch-kaposi-2018.md): detailed follow-up to abstract survey.
- [Two-dimensional type theory (2012)](licata-harper-2012.md): selected §§2–4; strict groupoids, limited universe, Boolean canonicity versus undecidable conversion.

Next: read CCHM and subsequent computational/normalization results comparatively, followed by logical relations and remaining foundational alternatives. No new proof increment.

## Cubical computation: comparative reading

[Comparison of cubical and observational computation](cubical-comparison.md) distinguishes geometric syntax, partial boundary extension, universe composition, cubical realizability and open-term normalization. All four papers studied in selected sections; no full proof reconstruction. Next read logical relations for the indexed M-type obstruction and additional Cartesian cubical models, then return to outstanding observational alternatives. No proof increment.

## Logical relations and computational meaning (9 December 2026)

- [Classical logical relations](logical-relations-1983-2014.md): Reynolds primary-source excerpts only; selected sections of Hermida–Reddy–Robinson (2014).
- [Proofs for free (2012)](proofs-for-free-2012.md): PTS translation and abstraction theorem, selected §3.
- [Dependent reflexive graph model (2014)](atkey-ghani-johann-2014.md): selected §§2,4–5; restricted universe and indexed initiality.
- [Bisimulation as a logical relation (2022)](bisimulation-logical-relation-2022.md): selected powerset lifting and strong bisimulation argument.
- [CHTT I–II (2016)](chtt-i-ii-2016.md): selected semantic definitions; not full proof audit.
- [Comparison with the indexed M-type obstruction](relation-lifting-comparison.md): distinguishes preservation from total lifting. No new proof increment. Next: relation lifting for mixed-variance functors and coalgebras, higher-dimensional parametricity, then Cartesian cubical syntax/models and strict Rezk completion.

## Relation lifting and higher parametricity (9 December 2026)

- [Kurz–Velebil 2016](relation-lifting-2016.md): selected §§2.D,3.A,4.A; weak pullback criterion and coalgebraic coinduction.
- [Hermida–Reddy–Robinson 2019](predicate-logic-relations-2019.md): selected §§2,5–7; fibred adjunctions and change of base, strictness issue for exponentials.
- [Johann–Sojakova 2017](cubical-parametricity-2017.md): selected theorem statements and graph construction, conditional initial/final objects in System F models.
- [Sojakova–Johann 2018](proof-relevant-parametricity-2018.md): introduction, §6 and Thm.70 excerpt; two-dimensional proof relevance with propositional top-level relations.
- [Updated comparison](relation-lifting-comparison.md): no inference from a lifting of a functor to totality of the induced relation. Next: Ghani–Nordvall Forsberg–Orsanigo 2016 full paper, mixed-variance logical predicates in higher-order operational semantics, Cavallo–Harper internal parametricity, and Cartesian cubical models. No proof increment.

## Internal parametricity and mixed-variance invariants (9 December 2026)

- [Cavallo–Harper 2021](cavallo-harper-2021.md): §§2.3–2.5, 3.1–3.2 and selected §6; extent, relativity, bridge discreteness.
- [Ghani–Nordvall Forsberg–Orsanigo 2016](ghani-et-al-2016.md): selected §§2–6; identity extension of proof-relevant polymorphism, scope of later criticism.
- [Sterling–Harper 2021](logical-relations-as-types-2021.md): selected §§2–3,5; phase-separated parametricity, realignment, abstraction theorem.
- [Goncharov et al. 2024](logical-predicates-higher-order-2024.md): selected §3; mixed variance, relative invariants, contractive fixed points.
- [Comparative synthesis](internal-parametricity-comparison.md): distinct mechanisms of reconstruction and preservation. Next: Bernardy–Coquand–Moulin 2015 and Moulin's thesis, Cartesian cubical models and strict Rezk completion, then return to outstanding Shulman sources. No proof increment.

## Colored parametricity and coherence (9 December 2026)

- [Bernardy–Coquand–Moulin 2015](colored-parametricity-2015.md): selected §§2–5, strict unary reconstruction, explicit isomorphisms, refined presheaves.
- [Moulin 2016](moulin-2016.md): thesis overview and selected Ch.3 rules and Thms.3–4; earlier metatheorems surveyed, not reconstructed.
- [Bocquet 2023](equational-coherence-2023.md): selected §§6,8–9; conditional Morita equivalence and relative truncation.
- [Cartesian cubical syntax/models](cartesian-models-2021.md): surveyed abstract and indexed primary PDF excerpts only; full text retrieval blocked.

Next: full Cartesian model paper, Orton–Pitts topos axioms, strict Rezk completion and remaining Shulman papers. Distinguish judgemental reconstruction, propositional reconstruction, and conservativity of adding equations. No proof increment.

## Semantic fibrancy and completion (9 December 2026)

- [Orton–Pitts 2018](orton-pitts-2018.md): Fig.1, §§4–6 selected rules and proof of composition-structure realignment.
- [Cavallo–Mörtberg–Swan 2020](unifying-cubical-2020.md): weak cap law, strictification, line univalence and classifier theorem.
- [Awodey–Cavallo–Coquand–Riehl–Sattler 2026](equivariant-cubical-2026.md): selected §§1.5–1.6,5.3,6.3; symmetry and model theorem.
- [Bocquet, strict Rezk completion](bocquet-2023.md): expanded selected-section study of v2.
- [Ordinary Rezk completion](shulman/rezk-completion-2015.md) and [universe automorphisms](shulman/universe-automorphisms-2018.md): selected theorem/proof study.

## Coverage checkpoint

[Coverage and remaining work](COVERAGE.md) is the current planning index, superseding the historical next-reading suggestions in the accumulated notes. Broad coverage is not proof reconstruction or a completed novelty search. Research remains suspended.

## Track A — Globular foundations (9 December 2026)

- [Finster–Mimram 2017](catt-2017.md): pasting schemes, support restrictions, coherence syntax.
- [Benjamin–Finster–Mimram 2024](globular-models-2024.md): selected §6, initiality and equivalence of model categories.
- [Finster–Allioux–Sozeau 2021](internal-groupoids-2021.md): polynomial monads, opetopic multiplicativity and the internal groupoid equivalence.
- [Strict units 2022](strict-units-2022.md): three reductions, normalization and conservativity on operations.
- [Strict associativity and units 2024](strict-associativity-2024.md): insertion, strong termination and confluence.
- [Comparison](globular-comparison.md): coherence computation versus computational dependent identity.

Track B (universe-level algebra and constraints) is the next distinct reading subject. Track A remains a selected-section study; the weak groupoid syntax and possible extension to a full dependent calculus remain open reading questions. No new proof increment.

## Track B — Universe stratification (9 December 2026)

- [Bezem–Coquand–Dybjer–Escardó 2024 revision](explicit-universe-polymorphism-2024.md): selected §§3–5, level judgements, indexed products and constraints.
- [Bezem–Coquand 2022](universe-constraints-2022.md): Horn-clause characterization, constructive loop checking and uniform word problem.
- [Danielsson–Favier–Kubánek 2026](first-class-levels-2026.md): selected §§2–5, normalization and bidirectional decision theorem for first-class levels.
- [Timany–Sozeau 2018](cumulative-inductives-2018.md): selected §§2–6; cumulative inductive blocks and model soundness.
- [Comparison](universe-level-comparison.md): level entailment, inference, cumulativity and independent identity metatheory.

Next Track C: dependent realizability and interaction. For subsequent universe follow-up, see 2026 GAT presentation, impredicative imax canonical forms and universe-polymorphic elaboration. No proof increment.

## Track C — Computational meaning and interaction (9 December 2026)

- [Martin-Löf 1982](meaning-explanations-1982.md): canonical values, equality, hypothetical judgement.
- [Krivine 2005 lecture revision](classical-realizability-2005.md): saturated poles, stack semantics, adequation.
- [Girard 2001](ludics-2001.md): selected orthogonality, separation and incarnation proofs.
- [Dependent games 2015 and Yamada 2017](dependent-games.md): identity via intersections versus selected isomorphisms; revised Yamada PDF refutes univalence, contrary to earlier abstract.
- [Cubical assemblies](cubical-assemblies-2022.md): nullification and consistency with Church's thesis.
- [Comparative synthesis](interaction-comparison.md): computational meaning, interaction and higher identity are distinct obligations.

Next documentary priority: formalisation verification and remaining upstream comparison audit, rather than another broad bibliography expansion. No research increment.
