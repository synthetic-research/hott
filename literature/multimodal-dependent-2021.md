# Multimodal dependent type theory

Daniel Gratzer, G. A. Kavvos, Andreas Nuyts, Lars Birkedal, LMCS 17(3:11), 2021, [arXiv:2011.15021](https://arxiv.org/pdf/2011.15021), DOI 10.46298/LMCS-17(3:11)2021. Reading 9 December 2026: introduction, §2 pp. 6–10 (Fig. 2 and accompanying text), §10.5 pp. 57–58, Thms. 10.4–5. PDF screenshot failed; extracted text inspected. Consistency and canonicity are paper results reported in the abstract, not proof-reconstructed here. Normalization paper identified separately, not studied.

## Modal contexts

A mode theory is a 2-category. For μ:n→m, a lock L_μ takes a context at m to one at n. Modal type <μ|A> at m is formed from A in Γ,L_μ at n. Introduction modalizes a term in that locked context. Context extension x:(μ|A) is distinguished from an ordinary variable of modal type. Locks compose contravariantly: Γ,L_μ,L_ν=Γ,L_(μ◦ν), identity lock invisible. A 2-cell α:μ⇒ν gives a substitution Γ,L_ν→Γ,L_μ, used to reindex A to A^α. The simple combined variable rule accesses x as x^α:A^α in Γ,x:(μ|A),L_ν. The general rule examines the composite of all subsequent locks, ignoring intervening variable declarations for this purpose. Modal elimination replaces a variable annotated ν whose type is <μ|A> by one annotated ν◦μ of type A, with a dependent motive and modal beta. The general elimination is needed to construct the comparison between composed and nested modalities, not just the single-lock rule.

## Crisp induction

Section 10.5 distinguishes arbitrary modalities from a modality ν that is left adjoint to μ in the mode theory M_adj. The extra elimination rule under ν is derived, not postulated for all modalities. The derivation applies ordinary Boolean elimination to the motive modalized by μ, modalizes the resulting function by ν, uses the composition equivalence to apply it to supplied cases, and applies the counit. The required reindexing equality uses the triangle identity of the mode adjunction. Theorem 10.4: <ν|Bool> ≃ Bool; one direction via crisp elimination, the other by ordinary Boolean elimination, inverse paths by modal/crisp induction. Theorem 10.5 gives the analogous comparison <ν|Id_A(x,y)> ≃ Id_(<ν|A>)(mod_ν(x),mod_ν(y)). The paper does not assert that arbitrary modal operators preserve these positive type formers.

## Local scope

The structural restrictions explain why a crisp assumption is a judgemental restriction rather than an extra ordinary proposition about an element. This is relevant to the explicit crisp hypotheses in obstruction/tests/modal.ny and the upstream strong-universe construction. No mode-theory presentation and sound interpretation of Narya's parametric and higher-codata rules has been supplied by our audit. These theorems alone cannot justify the missing nonmodal-to-modal embedding. Next: read §4 algebraic syntax, the actual gluing proof, and Gratzer's [Normalization for multimodal type theory](https://arxiv.org/abs/2301.11842) with its mode-equality assumptions.
