# All (∞,1)-toposes have strict univalent universes

Michael Shulman, [arXiv:1904.07004v2](https://arxiv.org/pdf/1904.07004v2), 26 April 2019 (PDF dated April 30). Reading 8 December 2026: §§1, 3 (Defs. 3.1, 3.10 and Ex. 3.12), 5 (Cor. 5.10, Def. 5.11, Prop. 5.12, Thms. 5.20, 5.22), 6.1, 11.1–2 and Appendix A.25–28, selected proof passages. Screenshot request failed; extracted text inspected. Sections 7–10 and detailed coherence construction are still to be studied. This paper uses classical external mathematics and models Book HoTT with univalence as an axiom.

## 1. Structure versus existence

Definition 3.1 assigns to a morphism f:X→Y a small set of chosen structures, with pseudofunctorial restriction along pullbacks. The notation |F| denotes the underlying class of maps admitting some structure. A locally representable notion F has, for a fixed family over Z, an object F_X→Z such that maps Y→F_X over Z correspond naturally to structures on the pullback family over Y. Example 3.12 transfers local representability along a pullback-preserving functor with right adjoint: apply that adjoint to the representing object and pull back along the unit. This is the same categorical pattern as the earlier right-adjoint classifier reading, without identifying their notions of fibrancy.

Definition 5.11: relative acyclicity says that a chosen structure on a restriction along a cofibration can be extended to the larger underlying map, provided the latter admits a structure. It is permissible to replace its previous structure. Thus the existence of independent structures does not by itself give compatibility; an extension property is an additional hypothesis.

Corollary 5.10 constructs a universe for small-groupoid-valued locally representable structures under the model-topos hypotheses, using a cell-complex stack argument and a small-object construction. Proposition 5.12 then uses relative acyclicity to obtain a universe for the underlying class |F|. Its classification includes extension of the chosen codes (Remark 5.4), not merely existence of codes up to isomorphism.

## 2. Equivalence extension and universe fibrancy

Theorem 5.20 works in a simplicial Cisinski model category with homotopy invariant F. For sufficiently large relatively κ-presentable families, let i:A→B be a cofibration, D2→B and E1→A be |F|-algebras, and w:E1→i*D2 be a weak equivalence over A. It produces D1→B with the prescribed restriction E1, together with an equivalence v:D1→D2 extending w. The proof adapts the earlier extension theorem and uses homotopy invariance to ensure D1 belongs to |F|.

Theorem 5.22 adds right properness, local representability and relative acyclicity. For regular κ sharply larger than a threshold λ it constructs π:Ũ→U classifying relatively κ-presentable |F|-algebras, with U fibrant and π univalent. The proof separates three tasks:

- Obtain a universe with the code-extension property using structured classification.
- For a generating acyclic cofibration i:A→B and a family classified on A, factor its composite to B, bound the size, and use right properness and equivalence extension to obtain a family over B restricting to the given one. Extend its classifying map. This gives fibrancy of U.
- For univalence, show the projection Eq(Ũ)→U from the universal space of equivalences is an acyclic fibration. A lifting problem against a mono corresponds to the equivalence-extension problem; extending the classifying map completes the lift.

This proof skeleton is reconstructed from the statements and inspected passages, not a complete proof of size bounds or the small-object argument.

## 3. Scope of the theorem

Theorem 11.1 uses injective model structures on simplicial presheaves and left exact localizations to present every Grothendieck (∞,1)-topos by a type-theoretic model topos. The overview identifies the key device for injective fibrations: pointwise fibrations together with algebra structure for a cobar-based pointed endofunctor that rectifies coherent maps to natural maps. The details (Sections 7–10) remain to be read.

Theorem 11.2 and Appendix A.26 give interpretation of MLTT with strictly stable type formers, a hierarchy of univalent strict Tarski universes indexed by sufficiently large inaccessible cardinals, and numerous recursive higher inductive types. General closure of the universes under the latter is not established here. Remark A.28 states that the hierarchy is noncumulative: El(Lift(A)) is judgementally isomorphic, not judgementally equal, to El(A). Strict stability of substitution and closure under type formers are different from reduction of transport along univalence.

## 4. Comparison to the local work

The abstract methodology separates structured classification, extension of chosen structures, extension of equivalences, fibrancy and univalence, then strictification of the semantics. It offers precise categories for auditing the local comparison development. Relative acyclicity, for example, concerns extending a prescribed restricted structure, not merely generating some structure on each fibre. It is not our ComparisonDiagonalLifts: the map classes, equality, boundary maps and hypotheses are different.

The 2019 theorem is a semantic existence theorem for Book HoTT, not a reduction system, canonicity proof or decision procedure for HOTT. Its classical metatheory and inaccessible-cardinal assumptions must be explicit in comparisons. Neither it nor the displayed-coinduction theorem supplies a translation of its constructions into the pinned native checker. No new formalisation has been started.

Next reading: §3 local representability examples and §5 full universe construction, then §7–8 cobar algebra and injective fibrations, and Appendix A alongside Lumsdaine–Warren Local Universes and Gratzer–Shulman–Sterling Strict Universes for Grothendieck Topoi.
