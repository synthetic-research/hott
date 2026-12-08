# Cobar rectification and injective fibrations

Follow-up to [strict univalent universes](strict-univalent-universes-2019.md), Michael Shulman [arXiv:1904.07004v2](https://arxiv.org/pdf/1904.07004). Coverage 8 December 2026: selected §7 discussion and Definition 7.3; §8 Definition 8.17, Lemmas 8.19–21, Theorem 8.22 and Remark 8.24, Theorem 8.27 proof. PDF screenshot failed; extracted text read. Detailed latching-map induction and enriched adjunction definitions remain to audit.

## Strict versus coherent lifting

For simplicial presheaves, the forgetful functor U from diagrams to families indexed by objects has both adjoints F ⊣ U ⊣ G. The two-sided simplicial bar construction has degree n term (FU)^(n+1) X, faces from counit, degeneracies from unit. Its realization B(F,UF,UX) has augmentation q_X:B→X. Section 7 explains that maps from this object describe homotopy-coherent maps from X. A homotopy inverse of q_X yields a strict map homotopic to a coherent map, but a strict lift needs a strict section s with q_X s=id, so that a prescribed composite is retained exactly. The dual construction is used for injective fibrations. This is rectification with respect to diagram naturality, not conversion of object-language terms.

## Relative cobar

Write C(X)=C(G,UG,UX) for the totalization of the two-sided cosimplicial cobar, with natural coaugmentation ν_X:X→C(X). For f:X→Y, Definition 8.17 sets E_f=Y ×_{C(Y)} C(X). The maps λ_f=(f,ν_X):X→E_f and ρ_f:E_f→Y factor f. Lemma 8.19 establishes cartesianness of this factorization under preservation of pullbacks and the right adjoint hypothesis.

Theorem 8.22 assumes a simplicial F⊣U⊣G, simplicial model category N, UG Quillen counit-fibrant and inclusion of simplicial strong deformation retracts cofibrant in N. It characterizes injective fibrations as U-fibrations equipped with existence of a retraction of λ_f over Y. For objects this is U-fibrancy plus a retraction of ν_X. The proof: Lemma 8.20 gives injective fibrancy of ρ_f if f is a U-fibration; a retraction makes f a retract of ρ_f. Conversely an injective fibration is a U-fibration and λ_f is U-acyclic U-cofibrant by Lemma 8.21 and the hypotheses; its lift gives the retraction. Remark 8.24 explains how matching-object fibrations realize this rectification inductively for direct/elegant Reedy shapes, while in general the naturality condition is part of the operation.

Theorem 8.27 uses the characterization for a simplicially enriched Quillen unit-cofibrant monad T with simplicial right adjoint on a type-theoretic model topos. Algebras for T are coalgebras for the adjoint comonad; their category inherits the stated model-topos structure. The fibred structure is the product of underlying fibrational structure and the relative cobar retraction structure, locally representable by the cartesian factorization and relatively acyclic by Proposition 5.18. This supplies the input required by the universe theorem in §5.

## Scope

This is a precise method for converting pointwise data plus an extra coherent rectification operation into fibrations in a diagram model. It does not claim arbitrary coherent data can be rectified without hypotheses, nor does it give a computational HOTT universe. We have not identified a local functor, adjunction or rectification operation satisfying these hypotheses; the analogy to the local comparison-lift problem is not a reduction. Further reading: §§7–8 full proof, §§9–10 localization and inverse EI diagrams.
