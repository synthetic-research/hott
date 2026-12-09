# Strict universes for Grothendieck topoi

Daniel Gratzer, Michael Shulman and Jonathan Sterling, [arXiv:2202.12012v3](https://arxiv.org/pdf/2202.12012), 16 May 2024. Coverage 8 December 2026: abstract, §§1.1–1.2 (U8 and Lemma 1.1.7), §4.3–4.4 (Corollaries 4.3.2–3, 4.4.3; Lemma 4.4.1), §5.1 (Definition 5.1.3 and Lemmas 5.1.5–6). Screenshot failed; extracted text inspected. §§2–4.2 and §6 require deeper reading. Version is the preprint, not a verification of the final publication.

## Realignment

Given a pullback-stable class S of small maps and π:E→U in S, a monomorphism m:A→B and f:Q→B in S, suppose a cartesian square from m*f to π is already specified. U8 asks for a cartesian square from f to π extending the specified one exactly (on both domain and codomain maps). Genericity U5 follows by taking an empty restriction (Lemma 1.1.7, under its hypotheses). Realignment is more than selecting a code up to isomorphism. It permits replacement of an arbitrary initial classification while retaining the prescribed restriction.

For nested universes equipped with a cartesian monomorphism i:π_S→π_T, the code maps for dependent products may fail to commute with i, even though both classify the intended products. Section 1.2 uses realignment along the induced monomorphism on the polynomial-family domains to choose compatible product codes. This is a coherence problem of representation, not an identity eliminator.

## Construction and hierarchy

The paper adapts the earlier small-object method to a Grothendieck topos. It constructs the generic map as a transfinite colimit of cartesian inclusions, adjoining realignment problems for generating monomorphisms. Compactness brings a generator problem into an earlier stage. Section 4.1 proves saturation of realignable monomorphisms; Corollary 4.3.2 concludes all monomorphisms are realignable. Corollary 4.3.3 obtains U1–8 for the specified class of relatively κ-compact maps (κ satisfying the cardinal hypotheses). Lemma 4.4.1 constructs a cartesian monomorphism π_κ→π_μ for larger strongly inaccessible μ, by coordinating the transfinite constructions. Corollary 4.4.3 gives the indexed hierarchy with each smaller universe base small at the larger level. These results use external categorical and cardinal hypotheses, not an arbitrary internal choice principle.

Definition 5.1.3 formulates the internal operation as extension of a partial isomorphism into a total isomorphism, allowing its source code to vary. For each B:U and partial element of Σ(A:U)(A≅B), choose a total such element agreeing on its support. Lemmas 5.1.5–6 establish equivalence to external U8 by the generic partial-map classifier. The distinction between ordinary isomorphism here and homotopy equivalence matters.

## Comparison

This 1-topos result is not a theorem of computational univalence for a cumulative hierarchy of HOTT universes, nor does it silently strengthen the 2019 higher-topos theorem to that claim. It supplies semantic coherence for cumulative codes and tools used in cubical semantics and synthetic Tait computability. In the local research, distinguish extending a code, extending a fibrant family, extending an equivalence, and extending a specified bridge witness. No proof relates these to the local diagonal-lift criterion. Next read the full small-object argument and §6 applications; separately review directed plump ordering and local universes.
