# Towards third generation HOTT III: Univalent universes

Michael Shulman, CMU HoTT Seminar, 12 May 2022. [Primary slides](https://home.sandiego.edu/~shulman/papers/hott-cmu-day3.pdf). Studied pp. 4–5, 13–16, 63–77, 79–80 on 8 December 2026 from extracted text. Screenshot request failed. Not a reconstruction of the full model or coherence arguments.

## Right adjoint and recursive classifier

In the semicartesian presheaf setting the representable path power is dimension shift, (Path X)_n = X_(n⊕1). It preserves colimits, hence has a further right adjoint, with a slice-wise form. The first raw universe U^0 gives arbitrary correspondences. Let C_n denote the universal correspondence over the path object of U^n. The property is11(C_n) uses contractions of both directional fibres, not mere partner existence.

The predicate is11(C_0) is over Path(U^0), not U^0. Apply the fibrewise right adjoint to obtain U^1 over U^0. The resulting families have one-to-one correspondences, but these remain U^0-valued, so the universe is not closed under the required identity. In U^2 add classifying maps for C_1 into U^1 as well as is11. The displayed iteration is U^(n+1) = rightAdjoint_over_U^n(is11(C_n) × classif(C_n,U^n)). Take the inverse limit of the approximations. The talk states that its families have one-to-one, universe-valued identities. The index measures recursive fibrancy depth, not size levels.

## Higher coinduction and coherence

The limit is described as a terminal coalgebra involving the right adjoint. The talk proposes higher coinductive introduction of universe identity from one-to-one correspondence data, yielding a retraction. It explicitly excludes a general eta rule: higher destructors, symmetry data and cylinder fibration structures can carry additional information beyond the projected correspondence (pp. 69, 77). Closure of type formers requires coherent choice of the corresponding classification, e.g. strictification of the semantic identity rule for Σ. The presheaf model is labelled a theorem-in-progress and gluing for canonicity/normalization is conjectural (p. 72).

The later slides state a realization model structure for cubical objects in suitable type-theoretic model presheaf topoi and a trivial-fibration comparison from the universe path object to structured correspondences. The corollary claimed is interpretation in Grothendieck higher topoi. These are statements reported in slides, not independently verified theorems here. This is separate from the syntax-like presheaf model used for gluing.

## Significance for our work

The higher coinductive universe philosophy is already explicit in 2022 (pp. 79–80). The semantic classifier tower, our relative-boundary tower and the 2026 internal five-field fibrancy predicate must be distinguished: a classifier construction is not automatically a uniform native reduction rule. The additional data in universe identity cautions against generic reconstruction from ordinary projection; compare the local projection counterexamples, without claiming equivalence or novelty. Next read pp. 17–62, including the exact exponential and raw-universe construction, and reconstruct the slice adjunction and closure theorem before any formalisation.
