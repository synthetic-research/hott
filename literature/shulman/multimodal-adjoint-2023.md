# Semantics of multimodal adjoint type theory

Michael Shulman, ENTICS 3, 15 November 2023, [DOI 10.46298/entics.12300](https://doi.org/10.46298/entics.12300), [arXiv PDF](https://arxiv.org/pdf/2303.02572). Reading 9 December 2026: introduction, Defs. 4.2–3, Lemmas 4.6–9, Cor. 4.13, Lemma 4.14 (selected), §5.2, Lemma 5.5, theorem-schema 5.7, Thms. 6.1, 6.3, 6.5, Example 6.11. PDF screenshot failed; extracted text inspected. §§2–3 rules and full proofs of §§5.3–5.5 not reconstructed.

## Co-dextrification

Given pseudofunctor C:L→Cat, assume L κ-small for infinite regular κ, each C_p has κ-small limits and C_μ preserves them. The lax slice L/r has objects μ:p→r, arrows μ→ν given by ρ:p→q and α:μ⇒νρ, and compatible 2-cells. Define Ĉ_r as oplax limit of the diagram over this slice. Its objects are Γ^μ in C_p, with compatible maps Γ^ν→C_ρ Γ^μ for each α as above. Postcomposition induces restriction lock Ĉ_s→Ĉ_r for ϖ:r→s by evaluating at ϖμ. This direction requires no prior left adjoint to C_ϖ.

For evaluation L^ϖ:Ĉ_s→C_r, Lemma 4.6 constructs right adjoint R^ϖ:
(R^ϖ Γ)^ν = lim_{(σ:r→p, β:ϖ⇒νσ)} C_σ Γ, for ν:p→s.
The oplax structure comes from composing the factorization 2-cells, using preservation of limits. The counit evaluates at (id_r,id_ϖ); maps Δ→R^ϖΓ are determined by Δ^ϖ→Γ via Δ^ν→C_σ Δ^ϖ→C_σ Γ. At ϖ=id_r this counit is iso (initial object in indexing category), making R^r fully faithful.

Lemma 4.9 constructs the right adjoint to the lock for ϖ. Take the limit in Ĉ_s over R^(ϖμ)(Δ^μ) and the compatibility cospans R^(ϖν)(Δ^ν)→R^(ϖν)(C_ρΔ^μ)←R^(ϖμ)(Δ^μ). The cone condition is exactly the transpose of oplax naturality for a map from the restricted context to Δ. Cor. 4.13 supplies coherent functoriality of the adjoints. Lemma 4.14 gives pseudonaturality of evaluation at the identity, L^r. This is an enlarged context category presenting the original one, not existence of a left adjoint in the original C itself.

## Type formation and semantic scope

Use local universes: a type at context Γ in Ĉ_p is (V,E,code) with V in C_p, E a type over V, and code:L^pΓ→V (equivalently Γ→R^pV). Substitution changes the code by composition. Lemma 5.5 obtains representable comprehension from the adjoints of the indicated composites; formula (5.6) is the pullback of a reindexed display. Theorem-schema 5.7 transfers weakly stable type formers of the local-universes construction to strictly stable ones, using finite-limit preservation and Lemma 5.4 on dependent products of pullbacks of maps in the image of R^p.

Theorem 6.1 combines the modal type-former existence results; Theorem 6.3 applies under local cartesian closure, small limits, preservation and the specified existing right adjoints, yielding extensional MATT. Theorem 6.5 applies to finite diagrams of Grothendieck topoi and geometric morphisms: inverse image is represented by positive modalities, direct image by negative modalities. Example 6.11 connects the idempotent comonad case to crisp type theory and the local-topos case to spatial type theory. These are 1-categorical/extensional semantic results, not a soundness theorem for Narya or an intensional normalization proof. The paper explicitly qualifies several higher/inductive/universe extensions as future or expected work. Do not derive a modal embedding theorem for our counterexample from these results. Compare [MTT syntax](../multimodal-dependent-2021.md) and [amazing right adjoint](amazing-right-adjoint.md).
