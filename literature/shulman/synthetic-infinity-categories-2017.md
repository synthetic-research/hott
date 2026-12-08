# A type theory for synthetic ∞-categories

Emily Riehl and Michael Shulman, [arXiv:1705.07442v5](https://arxiv.org/pdf/1705.07442v5), corrected 8 June 2023, originally published 2017. Reading 8 December 2026: introduction, selected Proposition 4.10, Definitions 5.1–3, Theorem 5.5, Propositions 5.14–16, 5.20, Definition 8.2, Proposition 8.4, Theorem 8.5, Theorems 9.1, 9.5, 9.7, Definition 10.6 and Lemma 10.7, Appendix A.16–21 and Remark A.19. Screenshot failed; extracted text inspected. Full shape syntax, associativity proof, adjunctions and model proof not fully reconstructed.

## Shape-based syntax and the Segal condition

The authors extend HoTT with a separate shape language containing a directed ordered interval 2, with endpoints 0,1. In that language Δ²={(s,t):2×2 | t≤s}. An extension type for an inclusion φ⊆ψ consists of sections over ψ with prescribed, judgementally matching restriction to φ. This is not an ordinary function type plus a propositional equality witness. The extension extensionality axiom is a separate assumption.

Write hom_A(x,y) for maps from Δ¹ into A with fixed endpoints, and hom²_A(f,g;h) for extensions over Δ² of the three specified edges. Definition 5.3 requires isContr(Σ(h:hom_A(x,z)).hom²_A(f,g;h)) for all composable f,g. The centre supplies both composition and a triangle. Theorem 5.5 rewrites the condition as equivalence of restriction (Δ²→A)→(Λ²_1→A). The contractibility applies to the *pair* of the composite and its witness, not arbitrary fillers for all prescribed boundaries. Associativity and compatibility with higher identity follow from the shape rules and Segal condition; Appendix A.21 establishes correspondence to Segal spaces in the Reedy bisimplicial model. The low-dimensional axiom is not a proof that general Kan fibrancy follows from 2-dimensional tests.

## Covariance and directed Yoneda

For C:A→U, a directed arrow f:x→y, and u:C(x), Definition 8.2 requires the type Σ(v:C(y)).hom_C(f)(u,v) to be contractible. The centre determines f_*u and the lift over f. Proposition 8.4 expresses this as contractibility of an extension type on the interval with initial endpoint prescribed. Theorem 8.5 gives the equivalent homotopy-pullback condition for the square formed by endpoint evaluation on the arrows in the total space and base.

For A Segal, C covariant and a:A, Theorem 9.1 gives

    (Π(x:A). hom_A(a,x) → C(x)) ≃ C(a).

Evaluation at id_a and transport of u along each f are the maps. The proof uses the identity transport law and naturality of fibrewise maps between covariant families, with funext. Naturality need not be supplied as separate data in the theorem. The dependent version, Thm. 9.5, has C(x,f) covariant over the total space Σ(x:A).hom_A(a,x) and compares Π(x,f).C(x,f) to C(a,id_a). The proof reduces to Thm. 9.7: on a type with initial b, evaluate a covariant section at b. Choose the centre arrow b→x of each contractible hom-type; transport along those arrows extends the prescribed element at b. Contractibility of the lifts proves that any section agrees with that extension; funext supplies equality of sections.

This resembles J in form, but it concerns covariant families and directed arrows, with the Segal hypothesis for the representable construction. It is not unrestricted identity induction or a judgemental beta rule.

## Rezk completeness

For a Segal type, idtoiso:(x=y)→(x≅_A y) is defined by ordinary path induction. Definition 10.6 requires this to be an equivalence. Thus directed homs, invertible directed homs and ordinary paths have distinct roles; the last two are compared only under completeness. Lemma 10.7 identifies transport along idtoiso(e) in a covariant family with transport along e in the ordinary identity type by path induction.

## Semantic scope

Appendix A.16 constructs pseudo-stable extension types by pullbacks of the enriched restriction/lifting object for a shape monomorphism and a fibration. The inclusion is fixed in the empty context in the syntax; the proof notes that the needed exponential property need not hold for general slice-dependent shapes. A.17 interprets relative function extensionality. A.18 uses local-universes coherence for strict stability, with the syntactic initiality step stated as an implication rather than a separately reconstructed proof here. Ordinary HoTT is modeled in the Reedy bisimplicial model, not directly in the complete Segal space localization; Segal/Rezk types are identified within that model. Appendix A.19 explicitly distinguishes models with and without universe types.

## Comparison to HOTT and local work

The directed shape interval is an explicit additional primitive, not derived from the identity rules. The theory is therefore a comparative source, not a realization of our interval-free objective. Its relative extension, contractible lifted-arrow type and local completeness give three different conditions that can be compared to the HOTT literature without equating them. The results are not computational adequacy or a native universe transport algorithm. In particular the Segal theorem does not license extrapolating our finite comparison fillers to all dimensions. No reduction of our local comparison criterion to the Segal or covariance condition is known. Next reading: full §2–4 syntax, §5 proof of associativity and §11 adjunctions; compare the modalities paper separately.
