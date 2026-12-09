# Relation lifting, a survey

Alexander Kurz and Jiří Velebil, JLAMP 85 (2016), 475–499. [Author preprint](https://alexhkurz.github.io/papers/kv-relation-lifting.pdf), 32 pages. Read 9 December 2026: selected §§2.D,3.A,4.A, Props.2.10–11, Thms.2.12,3.1, Defs.4.1,4.5, Prop.4.6, Thm.4.8. Screenshot of preprint p.8 inspected. Ordered, enriched and modal-logic extensions not audited.

A relation R from X to Y has a tabulation with projections p:R→X, q:R→Y. For F:Set→Set, the Barr lifting is the image of (Fp,Fq):FR→FX×FY. With ordinary classical Set assumptions (epis split), this is independent of the representing span: the comparison to the tabulation is surjective, and F preserves split epis. Prop.2.10.

For a commuting square W→A,B→C, the relation of its span is included in the relation of the cospan. Equality holds iff the map W→A×_C B is surjective (weak pullback, Prop.2.11). Relational composition is represented by pulling back the two tabulations over their middle object, then taking the image. Applying F to that construction gives Fbar(S∘R) ⊆ Fbar(S)∘Fbar(R); equality for every pair iff F preserves weak pullbacks (Thm.2.12). Thm.3.1 expresses the universal property of Rel via graph adjoints, the weak pullback equation and split-epi equation. This is about covariant endofunctors, not arbitrary mixed-variance type constructors.

For fixed F and coalgebras c:X→FX, d:Y→FY, an F-bisimulation R is a post-fixed point of (c×d)^* Fbar. Aczel–Mendler bisimulation equips R with a coalgebra structure whose projections are coalgebra maps. Equivalence of the formulations (Prop.4.6) uses splitting of epis in Set, so retaining witnesses in constructive dependent type theory is a distinct issue.

If a final coalgebra exists and F preserves weak pullbacks, Thm.4.8 identifies bisimilarity with equality of final behaviours. One implication is finality applied to the two projection maps of a bisimulation coalgebra. Conversely the kernel pair of the final map is a pullback; applying F gives a weak pullback and hence the coalgebra structure on that relation. The theorem is not a blanket existence assertion for final coalgebras in Set.

Scope: our indexed proposal changes the specification and relates distinct branch types, rather than using a fixed F and its canonical lifting of the recursive-state relation. The theorem says nothing about totality of an arbitrary relation on carriers. No translation into the raw higher isBisim signature established.
