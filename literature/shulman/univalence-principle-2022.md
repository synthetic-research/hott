# The Univalence Principle

Benedikt Ahrens, Paige Randall North, Michael Shulman and Dimitris Tsementzis, [arXiv:2102.06275v3](https://arxiv.org/abs/2102.06275v3), 29 August 2022. Related short version [A Higher Structure Identity Principle](https://arxiv.org/abs/2004.06572v3), abstract surveyed only. Reading 8 December 2026 JST: book introduction, selected Chs. 5–6 and 16–17, Definitions 5.1–2, 6.3, 16.3, 16.7–8, 17.1, 17.7, Theorems 6.2, 6.4, 16.10–11, 17.6, 17.11, Lemmas 17.9–10, Cor. 17.12 and Ch. 19. Screenshot failed; extracted text accessible. Chs. 4, 14–15 and the examples require deeper reading. No claim of full book reconstruction.

## Signatures and indiscernibility

The framework uses two-level type theory, with strict/exo equality for external indexing and fibrant identity for the mathematical objects. Diagram signatures and more general functorial signatures describe a finite height of dependent sorts. A structure M consists recursively of its base sorts M⊥ and a structure M′ for the derivative signature determined by M⊥.

For a,b in a bottom sort K of M, add a fresh formal element (the joker) to that sort. Reindex the higher structure along the map interpreting the fresh element as a, yielding ∂aM; similarly for b. The restrictions to the old sorts are canonically identified with M′. An indiscernibility a≍b is an identification between ∂aM and ∂bM that restricts to the identity on the old structure, with the specified comparison identifications (Def. 16.3; Ch. 5 presents levelwise equivalences instead, justified by Prop. 15.8). It is not just a family of unrelated pointwise equivalences. The relative condition prevents changing the existing context in order to make the two objects look alike.

Local univalence requires the canonical idtoindisc:(a=b)→(a≍b) to be an equivalence. Global univalence of a structure means local univalence in its bottom sorts and recursively in the derivative (Def. 16.8). Lemma 16.9 makes this a fibrant proposition on the type of structures. Theorems 16.10–11 bound the bottom sorts of a univalent height-n signature by (n−2)-truncation and the type of univalent structures by (n−1)-truncation. Thus finite signature height is a genuine qualification; the theory is not a construction of arbitrary unbounded coherent infinity categories.

## Structural equivalence

For diagram structures, Def. 6.3 requires split essential surjectivity on relative matching fibres, up to indiscernibility. Theorem 6.4 (proved by Thm. 17.11 for the general functorial case) states that for two univalent structures M,N of the same signature the canonical map

    (M=N) → (M≃N)

is an equivalence. Here ≃ is the specific structured equivalence of the source, not an equivalence of carriers alone.

Proof mechanism: Thm. 17.6 first compares levelwise equivalences (Prop. 15.8 identifies these with identities) and split-surjective equivalences. Induction on height gives a levelwise equivalence in the derivative. A split-surjective map on the bottom sorts has a right inverse; Lemma 17.5 reflects indiscernibility via the derivative equivalence, and source univalence turns it into the left inverse law. The proof checks recovery of the chosen right inverse; levelwise equivalence is propositional. Lemma 17.10 replaces equalities in split-surjectivity data by target indiscernibilities using target univalence, inductively in the relative signature. Both source and target univalence are therefore used in the main theorem. The detailed naturality diagram of Lemma 17.5 has not been verified line by line. Cor. 17.12 transports any axiom in the specified fibrant language along the resulting identification.

The source distinguishes split and merely truncated surjectivity; the general weak-equivalence theorem and universal univalent completion are left open (Ch. 19). Ordinary univalent categories specialize the theorem to categorical equivalence. The result concerns identity of mathematical structures in an already univalent theory, not a proof of computational univalence of its foundational universe.

## Local comparison

Indiscernibility uses the dependency structure of a signature rather than a pre-existing composition operation. This is worth studying as an account of identity of structured objects. It does not make raw POTT bridges identical to indiscernibilities or imply our ComparisonBisimulation. Our formalisation compares chosen fibrancy data using outer equality, and does not implement these functorial signatures or the relative derivative construction. For Synthetic's mathematical representation this is a relevant general design principle, but not an instruction to adopt this signature calculus without analysis.

Next: reconstruct the derivative of a category signature in Chs. 3–4, its relative indiscernibility, Prop. 15.8 and the proof of Lemma 17.5; compare Ahrens–Kapulkin–Shulman on univalent categories.
