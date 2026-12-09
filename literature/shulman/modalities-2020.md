# Modalities in homotopy type theory

Egbert Rijke, Michael Shulman and Bas Spitters, LMCS 16(1:2), 2020, [arXiv v6](https://arxiv.org/abs/1706.07526v6). Reading 8 December 2026 JST: selected §§1.1–1.4 (Definitions 1.2–4, 1.30, Lemma 1.17, Theorems 1.18, 1.32, 1.34, 1.41, 1.53–54 and Corollary 1.42), §§2.1–2.3 (Definitions 2.1–2 and Theorems 2.18–19), §3.1 (Theorems 3.1, 3.11). PDF screenshot failed; extracted text inspected. Not a full proof audit; localization HIT and appendix semantics require further reading.

## Reflection and dependent elimination

A reflective subuniverse has a proposition-valued predicate M on U, reflection #A with M(#A), and η_A:A→#A with precomposition (#A→B)→(A→B) an equivalence for M(B). Modal types are exactly those whose unit is an equivalence. Theorem 1.18 gives uniqueness of reflection data for a fixed predicate (univalence identifies the reflecting types).

Theorem 1.32 gives three equivalent properties: closure under Σ over modal bases with modal fibres, unique dependent elimination, and connectedness of every unit. A type is #-connected if #A is contractible; maps are connected or modal according to their homotopy fibres. The Σ-closure to elimination argument compares functions into Σ(y:Y)P(y) with pairs of functions into modal Y and dependent sections of modal P. The total maps and the first component maps are equivalences, so the dependent section comparison is too. Conversely, unique dependent elimination yields the total-space comparison, giving a retraction of the unit of the total space and hence modality. These are equivalences of types, not automatically judgemental reduction laws.

## Factorization and classification

Theorem 1.34 factors a map f:X→Y via the canonical equivalence X≃Σ(y:Y)fib_f(y):

    Σ(y:Y)fib_f(y) → Σ(y:Y)#fib_f(y) → Y.

The first map applies the units in each fibre (connected by Thm. 1.32), the second is projection (modal by construction). For another connected/modal factorization, the induced map from each original fibre to the modal fibre of the second factor has the reflection universal property: maps into any modal Z extend along the connected map uniquely, using the decomposition of composite fibres as dependent sums. Uniqueness of reflection data (Lemma 1.17) gives contractibility of factorizations. Stability follows from equivalence of fibres under pullback. Theorems 1.53–54 recover the modality from a stable orthogonal factorization system.

Theorem 1.41 restricts univalent classification of families to a proposition-valued predicate on fibres; Corollary 1.42 applies this to connected and modal maps. This is classification of a property, not a chosen higher operation.

## Localization and left exactness

For a family f_i:A_i→B_i, locality of Z means each precomposition (B_i→Z)→(A_i→Z) is an equivalence. Thm. 2.18 constructs the reflective subuniverse of local types using a localization HIT; Thm. 2.19 shows nullification (B_i=1) is a modality. The latter follows by decomposing functions A_i→Σ(x:X)Y(x) into a function to X and a section, then using nullity of X and each Y(x). Arbitrary localization is not asserted Σ-closed.

Thm. 3.1 characterizes lex modalities by, among other conditions, preservation of pullbacks, equivalence #(x=y)→(ηx=ηy), and the 2-out-of-3 property of connected maps. In general truncation at n≥−1 is not lex (see discussion after Cor. 3.9). Thm. 3.11: for accessible modalities lexness is equivalent to modalness of the universe of small modal types in the canonical accessible extension to a larger universe. This has explicit accessibility and size hypotheses; it does not apply to an arbitrary predicate.

## Scope and local comparison

The internal reflective modalities here have a unit A→#A. Do not conflate them with the discrete context annotation or crisp variables used in the HOTT examples. Those may involve comonadic or multimodal operations with different typing. In particular the local isFibrant higher codata supplies chosen operations along bridges and is not established to be a proposition-valued reflective subuniverse of raw POTT. No reflection or lex modality for it has been constructed in our work. The cited modal-universe theorem does not supply HOTT universe fibrancy or native computation. The modal counterexample in the local obstruction note remains restricted to its actual assumptions.

Next: localization HIT rules and Appendix A, then separate source reading on crisp/multimodal adjunctions and the strong fibrancy construction.
