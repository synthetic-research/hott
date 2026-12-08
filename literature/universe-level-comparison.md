# Track B — Universe levels and stratification

9 December 2026. Comparison of selected readings, no new calculus.

| Source | Level structure | Established result | Limit |
| --- | --- | --- | --- |
| [Directed plump ordering](shulman/directed-plump-2022.md) | W-tree preorder, strict well-founded order and joins | Abstract order construction | No level checking algorithm |
| [Explicit universe polymorphism](explicit-universe-polymorphism-2024.md) | Separate level judgements, level and constraint products | Specified formation and conversion rules, constraint entailment | Normalization expected for its system |
| [Loop checking](universe-constraints-2022.md) | Finite presentation of inflationary semilattice | Decidable entailment and loop detection | Not annotation inference or whole calculus |
| [First-class levels](first-class-levels-2026.md) | Level type, explicit lifts, unbounded type judgement | Consistency, WH normalization, decidable conversion and bidirectional checking | No univalence or implicit cumulativity |
| [Cumulative inductives](cumulative-inductives-2018.md) | Cumulative block comparison | Set-model soundness, consistency | Not HOTT or general conversion metatheory |

Three independent choices: (1) what level expressions and constraints denote, (2) whether polymorphism is prenex, separately quantified or first-class, and (3) whether universe inclusions use explicit lifts, cumulativity, or some other interpretation. A well-founded level algebra alone does not justify type former rules. Constraint entailment is not synthesis of the missing annotations. A non-small type judgement does not permit a universe of all types.

For a universe code A:U_l, ordinary identity of codes is an identity in U_l, hence generally at l+1. The equivalence type between decoded A,B at l can lie at l. Univalence identifies these up to equivalence, not by silently lowering the identity type or equating levels. This is a size issue to account for, not a contradiction. A recursive native fibrancy predicate must have an explicitly justified size assignment, including its higher witnesses; neither the directed plump order nor normalization of first-class levels alone provides it. Do not claim any necessity of first-class levels or cumulativity for HOTT. The native stratification and metatheory remain separate open obligations.

Further identified but not studied: Bezem et al. 2026 generalized algebraic presentation (arXiv:2603.04010), CSL 2026 canonical imax forms (DOI 10.4230/LIPIcs.CSL.2026.39), Sozeau–Tabareau 2014 Universe Polymorphism in Coq, algebraic universe inference. Move to Track C for the next broad gap. All four PDFs extracted, screenshots failed; no external mechanisation run or source change.
