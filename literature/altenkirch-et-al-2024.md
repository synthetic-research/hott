# Internal Parametricity, without an Interval

Thorsten Altenkirch, Yorgo Chamoun, Ambrus Kaposi and Michael Shulman, POPL 2024, PACMPL 8, article 78. [DOI](https://doi.org/10.1145/3632920); [arXiv v2, 15 November 2023](https://arxiv.org/html/2307.06448v2).

Coverage: selected introduction (including metatheory/related work), theorem 5.4 and §6 inspected on 8 December 2026; the full equations, isomorphism proof and gluing construction have not been independently reconstructed.

## Definitions and architecture

The authors extend MLTT with internal parametricity operations. Higher cube structure follows from iteration, face, degeneracy and symmetry operations rather than an interval sort. The theory studied uses spans rather than Reedy-fibrant relations; the local and global syntaxes are treated separately.

## Published results

- §3 gives a presheaf model over the BCH cube category.
- §4 establishes an isomorphism of local and global syntaxes.
- §5 constructs a gluing model for the global theory. Theorem 5.4 states that every closed Boolean term in either syntax equals true or false in the syntax. The proof uses gluing and initiality, then transfers the conclusion across the syntax isomorphism.

## Explicit limits (§6)

The authors list indexed bridge types, Reedy fibrancy, strictification of the relevant type-former isomorphisms, and Kan fibrancy as additions toward HOTT. They also leave general higher inductive/coinductive types and extending canonicity to normalization for future work. These are limits of this paper, not claims about the state of subsequent work.

## Our comparison

This supplies a successful interval-free computational fragment and a proof architecture. It does not establish computational univalence, universe fibrancy or decidable checking for full HOTT. Our Narya comparison development uses further experimental constructs; a checker accepting it does not instantiate the paper's canonicity theorem. No independent mechanisation of the paper's syntax-isomorphism and gluing proofs is identified in this repository. See the [technical reconstruction](altenkirch-et-al-2024-technical.md) for a second pass through §§2–5 (8 December 2026): the principal signatures, five dimension equations, type-former comparisons, syntax roundtrips and canonicity proof skeleton. Individual substitution/coherence checks and a machine-checked reconstruction remain outstanding.
