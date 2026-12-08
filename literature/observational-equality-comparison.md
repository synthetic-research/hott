# Comparison: observational equality and computational identity

9 December 2026. Comparative reading, not a new calculus.

| Source | Equality | Universe | Elimination/computation | Evidence |
| --- | --- | --- | --- | --- |
| [OTT 2007](observational-equality-2007.md) | Heterogeneous proof-irrelevant structural equality | Structural code equality in restricted core | Coercion/coherence; refined type-directed conversion eliminates reflexive coercions | Paper proof sketches and consistency argument |
| [TTobs 2022](ttobs-2022.md) | Homogeneous equality in Ω | Structural equality of relevant codes; propositional extensionality | Type-directed cast; generic cast-refl typal in basic theory | Weak-head normalization, consistency, canonicity, decidable checking; reported Agda metatheory |
| [HOTT 2022](towards-hott-2022.md) | Proof-relevant telescope equality and family congruence | Proof-relevant one-to-one correspondences | Proposed weak J beta | Extended abstract, checking and model questions open |
| [POTT 2024](altenkirch-et-al-2024-technical.md) | Raw spans with separate extensional Eq | Span construction, one-sided universe projection law | Dimension operations | Boolean canonicity in paper's calculus |
| [MTT normalization 2026](normalization-mtt-2026.md) | Ordinary identity in modal calculus | Its own specified universe structure | Normalization via modal gluing and realignment | Decidable checking conditional on decidable mode theory |

The shared computational pattern of function transport is backward alignment of arguments, then forward transport of outputs. That similarity does not transfer the normalization proof between theories. OTT and TTobs erase equality proofs, while HOTT must retain higher equality information. Nor is the basic 2022 TTobs cast-refl law equivalent to strict J beta in its separate Id extension. Universe structural equality of codes cannot stand for unrestricted univalence. The MTT gluing proof explains why renaming structure, reflection and reification must be explicit to obtain normalization rather than closed-term canonicity alone. No local proof source has changed; original research remains suspended.

## Further comparison (9 December 2026)

[CCobs 2023](impredicative-observational-2023.md) distinguishes computational normalization from impredicative logical strength. [CICobs 2025](observational-cic-2025.md) adds strict cast conversion on convertible types, sufficient for Fordism with proof-irrelevant index witnesses. This does not extend to arbitrary proof-relevant identities. [Interval-free syntax 2018](altenkirch-kaposi-2018.md) proposes proof-relevant relation with contraction fields, but identifies stuck dimension swaps; named-dimension computation remains a separate fragment. [2TT 2012](licata-harper-2012.md) demonstrates definitional Boolean canonicity with nontrivial type automorphism, strict groupoid equations and undecidable conversion. None supplies full untruncated computational identity with decidable checking.
