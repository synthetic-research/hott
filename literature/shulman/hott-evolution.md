# HOTT: initial comparison of the 2022, 2024 and 2026 accounts

Based on the three CMU presentations, [POPL 2024](../altenkirch-et-al-2024.md) (especially introduction and §6), and [April 2026](coinductive-universes-2026.md) (especially pp. 24–42). This records differences in formulation, not proof of incompatibility or equivalence.

| Topic | 2022 CMU | 2024 POPL | April 2026 |
| --- | --- | --- | --- |
| Substrate | Proposed observational Id and telescope ap | Span-based internal parametricity; local and global syntax | POTT raw bridges and higher codata |
| Symmetry | Transpose repairs stuck degeneracies; semicartesian action | Explicit symmetry equations in restricted calculus | Transposition part of POTT, mostly omitted in talk |
| Universe relation | Structured one-to-one correspondence retraction | Kan fibrancy deferred | Raw POTT correspondence; fibrant universe identity compared to recursive bisimulation |
| Fibrancy | Contractible directional fibres and semantic recursive classifier | Reedy and Kan fibrancy deferred | Higher eliminators trr, liftr, trl, liftl, id |
| J | Derived with typal beta | Full identity beyond scope | Derived with propositional beta, reported mechanised |
| Metatheory | Model proposals and computational conjecture | Boolean canonicity in specified fragment | POTT normalization correctness conjectural; native HOTT inductive/universe computation unfinished |

The raw universe correspondence and the recursively fibrant universe are different objects. In particular, the earlier 1-1-Corr structure uses contraction of dependent sums, whereas the 2026 definition of bisimulation recursively asks for partner existence and comparison of identity types. Contractibility, when established for fibrant types, must use the appropriate identity; this does not impose outer equality uniqueness on a raw POTT relation. We have not reconstructed the equivalence of the two characterizations. Our local modal counterexample to a generic indexed principle cannot refute the later theorem merely by a similarity of signatures.

## Questions for literature reconstruction (not new research hypotheses)

1. Precisely what is the right adjoint in each presentation, and which internal higher-codata rules model it?
2. What data are forgotten by projection from universe identities at each stage? Which beta laws are judgemental and which eta laws are not asserted?
3. Which semantic hypotheses give contractibility of directional fibres and how does the 2026 bisimulation recover conventional equivalence?
4. Which coherence/strictification results are needed for the raw universe and fibrant universe respectively?
5. What part of the 2022 proposed syntax is actually covered by the 2024 gluing proof?

The intervening presentations have now been sampled; see the addendum below. No proof file has been changed and no new foundational increment has been started.

## Addendum: intervening presentations (8 December 2026)

The [September 2022 talk](chapman-2022.md) already uses bitotality together with congruence of the identity family, not just the spring seminar's contractible-fibre formulation. The [January 2024 talk](autonomy-2024.md) presents one-to-one correspondences again for philosophical exposition. Thus the chronology is not a simple replacement of one definition by another. The [April 2025 talk](texas-state-2025.md) gives the inverse-transport argument explicitly; the [May 2025 talk](asl-2025.md) makes the recursive field and its limitations explicit. In particular the latter states that double heterogeneity requires higher codata, not the ordinary bisimulation shown on its slides. The exact equivalence between formulations remains to be reconstructed. Historical claims about native computation must be dated; in May 2025 the native transport fields were reported noncomputing, while the internal fibrancy model had a universe computation gap.

All HOTT presentations listed in the author's index as inspected on 8 December 2026 now have selected-section records; none is thereby certified fully reconstructed. Next priority: source-level reconstruction of the 2024 POTT equations, right adjoint and higher codata, then the semantic universe literature. The current reading does not close any of the four connections (semantic classifier, internal predicate, universe identity, native computation).
