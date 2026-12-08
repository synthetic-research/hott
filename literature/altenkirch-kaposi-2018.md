# Towards a Cubical Type Theory without an Interval

Thorsten Altenkirch and Ambrus Kaposi, TYPES 2015 proceedings, published 15 March 2018, LIPIcs 69, 3:1–3:27. [Publisher and primary source](https://doi.org/10.4230/LIPIcs.TYPES.2015.3).

Coverage updated 9 December 2026: selected introduction, §§2.3, 2.8–2.9, §3 introduction and Appendix A excerpt, [author PDF](https://akaposi.github.io/towards_a_cubical_tt_without_interval.pdf). Screenshot failed; text accessible. Full named-dimension syntax and operational semantics not reconstructed.

## Author claims (abstract)

The aim is to define identity recursively on type structure, letting geometry follow from those definitions. Their syntax nevertheless explicitly represents cubes, for example a line as a telescope containing two endpoints and an equality. They describe two stages: a naive internal-parametricity syntax extended toward univalence by changing the universe interpretation; and a named-dimension parametric calculus with operational semantics. The former lacks a known computational account; extending the latter to univalence is deferred.

## Limits and comparison

This is not a completed computationally univalent calculus. The absence of an interval does not imply that geometric structure is absent from the syntax. The 2024 internal-parametricity paper is a natural successor to study, not evidence that the earlier univalence gap was closed. No source-faithful formalisation is identified in this repository. Selected technical comparison follows.

## Technical follow-up

The external translation extends contexts by two endpoints and their relation, acts functorially on substitutions, and sends terms to related terms at translated types. At a dependent product the relation universally quantifies over two arguments and a witness relating them. At the raw universe it is the space of relations. The reflexivity substitution R internalizes the translation; S interchanges dimension order.

Section 2.8 replaces the raw universe interpretation by a relation with eight associated operations: two directions each of coe (chosen partner), coh (witness), uncoe (path to any other partner), uncoh (dependent path comparing witnesses). The latter two express contraction of total partner fibres using the very equality under construction. This is not a completed normalization argument. Coe for Σ uses the base lift to determine the fibre transport. Section 2.8.2 obtains square filling by applying coe/coh to a relative equality type; swapping dimensions gives the other orientations, used for uncoe/uncoh and the coherence clause of Π. Section 2.8.4 derives transport and based singleton contraction, not a proved strict J computation rule. The universe coercion clause is identity in this proposed syntax; do not read it as verified computational univalence.

Section 2.9 diagnoses a stuck substitution on a twice-translated variable. S naturality handles translated substitutions, not arbitrary ones; even the square filler constructed by conjugation with S can get stuck. Section 3 labels dimensions by fresh names, identifies contexts differing only in dimension order, and annotates lifted products with dimension sets. This removes explicit S in that calculus. Appendix A supplies operational rules for the named parametric fragment, without completeness or the univalent extension. The authors conjecture the appropriate renaming-presheaf semantics with uniform Kan operations. This anticipates the later POTT distinction between raw parametricity and fibrancy, but no equivalence of calculi is proved.

The introduction specifically contrasts computation of element coercion along univalence with congruence of an arbitrary universe-valued family applied to that identification. This is historical evidence of the same *kind* of computational gap as the local native probes; no necessity of our comparison criterion follows.
