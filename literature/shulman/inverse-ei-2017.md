# Univalence for inverse EI diagrams

Michael Shulman, HHA 19(2), 219–249 (2017), [arXiv:1508.02410v3](https://arxiv.org/abs/1508.02410), 29 March 2017. Reading 8 December 2026: introduction; selected §§3, 6–7 (Defs. 3.5, 3.9, 3.14–16, 7.4, 7.7; Thms. 3.13, 3.19, 6.4, 7.5, 7.10; Lemma 7.9, Cor. 7.12). Screenshot request failed; extracted PDF and journal introduction accessible. Detailed proofs of internal presentation and model equivalence in §§4–6 not reconstructed.

## Internalizing inverse shapes

Ordinary inverse categories have no nonidentity automorphisms. Inverse EI (∞,1)-categories instead have invertible endomorphisms and a well-founded dependency relation for noninvertible maps. To present them, the paper uses C-inverse categories: a well-founded set of indices I0, objects I(x) of the ambient category C, spans I(x)←I(x,y)→I(y) for y≺x with the specified prefibration condition, and associative composition on these spans. There is no span I(x,x) in the signature. Automorphisms in the resulting higher category are represented by the homotopy type of I(x); this differs from adding arbitrary endomorphisms to an ordinary inverse category.

A diagram over a base X has spans X←A_x→I(x), with a prefibration to X, and action maps A_x×_(I(x)) I(x,y)→A_y compatible with composition. Let I_<x be the down-closed strict predecessor category. Theorem 3.13 describes the next stage as a map from A_x to the indexed hom-object

    M_x A = C^(I_<x)(I(x,-), A).

This is over I(x)×X. Fibrancy of A is the condition that each A_x→M_x A is a fibration; relative maps use the pullback against the target's matching object. Fibrancy of the shape itself requires each I(x) fibrant and the family I(x,-) Reedy fibrant. That hypothesis is needed for the hom-object construction (Thm. 3.19); no arbitrary internally specified shape is covered.

## Gluing and inherited universes

The proof of Theorem 7.10 uses well-founded induction. By Lemma 7.9, once the category of predecessor diagrams is a type-theoretic fibration category, its matching functor is strong: preserves terminal objects, fibrations, pullbacks along fibrations and homotopy equivalences. In the equivalence-preservation argument, dependent products/local exponentials preserve equivalences using funext. The next diagram category is the fibrant comma/gluing category of this functor (Cor. 3.22 and Thm. 7.5). The gluing theorem from the earlier inverse-diagram paper supplies the inherited type-theoretic fibration structure and univalent universes. Induction with admissible Reedy limits gives the theorem for all indices. The theorem assumes C satisfies funext and the shape is fibrant and admissible; cloven/split structure is preserved if present.

For simplicial sets, the paper compares the internal inverse diagram model structure to the projective structure and then to a presheaf (∞,1)-category using the model comparison in §6. Corollary 7.12 gives univalent models for diagrams over inverse EI (∞,1)-categories, with the indicated inaccessible cardinal assumptions. The orbit category example gives equivariant homotopy theory for compact Lie groups. The detailed Quillen comparison is not audited here.

## Scope and relation to local work

This theorem provides a more flexible semantic treatment of symmetries than ordinary inverse diagrams. It does not establish that the BCH category, the local boundary tower or a proposed interaction calculus meets the inverse EI and admissibility hypotheses. Its gluing is a construction of models, distinct from the 2024 POTT gluing canonicity argument. It does not define reduction of transport for HOTT. The relationship to [earlier inverse diagrams](inverse-diagrams-2015.md) is explicit in the paper; the comparison to native HOTT is not a proved translation. Next: inspect §8's internal type-theoretic examples and complete the model-comparison reading.
