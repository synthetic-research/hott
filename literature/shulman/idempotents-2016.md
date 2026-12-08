# Idempotents in intensional type theory

Michael Shulman, LMCS 12(3:9), 2016, [arXiv:1507.03634](https://arxiv.org/abs/1507.03634), v3 PDF. Reading 8 December 2026: introduction, selected passages of §§4–9, notably Theorems 4.6, 5.3, 6.2, 7.1, 7.4, Corollary 7.5 and Definition 9.1. Screenshot request failed; PDF text accessible. The paper reports Coq verification; [Coq-HoTT declarations](https://hott.github.io/Coq-HoTT/coqdoc-html/HoTT.Idempotents.html) identified but not audited or executed here.

## Structure and existence

For f:X→X, a pre-idempotence witness I is a family I(x):f(f(x))=f(x). A quasi-idempotent also includes J(x):ap_f(I(x))=I(f(x)). A splitting consists of A, r:X→A, s:A→X and homotopies rs~id_A, sr~f. Every splitting yields I and J. Theorem 5.3 constructs a splitting from a quasi-idempotent using function extensionality. This is an existence characterization (there exist suitable I and J), not an assertion that every given I extends when f splits.

The construction uses

    A = Σ(a:N→X). Π(n:N). f(a_(n+1)) = a_n.
    s(a,α) = a_0
    r(x) = (λn.f(x), λn.I(x)).

Then sr=f judgementally on application. The difficult part is rs~id_A. Lemma 5.2 characterizes equality of (a,α) and (b,β) by component paths ξ_n:a_n=b_n with commuting squares α_n · ξ_n = ap_f(ξ_(n+1)) · β_n. The proof compares (a,α) and r(s(a,α)) through an intermediate sequence b_n=f(f(a_(n+1))), β_n=ap_(ff)(α_(n+1)). In the first comparison ξ_n=I(a_(n+1))·α_n. Naturality of I and J at a_(n+2) make the required square commute. In the second comparison construct paths b_n=f(a_0) by induction, starting with ap_f(α_0); the next step composes ap_f(α_(n+1)), I(a_(n+1)) inverse and the previous path. The proof checks commuting squares by a second induction. This is a proof skeleton reconstructed from the source, not an independent check of every path equality.

## Counterexamples and data retention

Theorem 4.6 constructs a nonsplittable pre-idempotent on BAut(C) for C the Cantor space, using addition of a C summand and C+C ≃ C. The contradiction rules out *any* coherent witness for this map, not just the initially selected I: a hypothetical I must be natural with respect to automorphisms of the input, and the flip of two C summands contradicts J. The detailed automorphism argument remains to be reconstructed. The assumptions include univalence and propositional truncation.

Theorem 6.2 gives Retr(X) as a retract of QIdem(X) by split and uli (the inverse-direction map induced by a retraction); the equality of these retraction structures uses univalence. Theorem 7.1 proves that splitting and taking the induced witness again recovers I, assuming funext. Corollary 7.5 rules out the general reverse composite uli∘split=id on QIdem(X), using the nontrivial 2-center of BAut(BAut(2)) (Theorem 7.4). Thus the chosen J need not be recovered. This is a higher path phenomenon, not an outer judgemental conversion failure.

## Small fully coherent type

Retr(X) involves quantification over A:Type and therefore resides at a higher universe than X. Define k=uli∘split on QIdem(X). Definition 9.1 defines Idem(X) by the same sequence construction applied to k, staying in X's universe:

    Idem(X) = Σ(a:N→QIdem(X)). Π(n:N). k(a_(n+1)) = a_n.

The type can be defined with funext; the equivalence with the type of retractions uses the relevant univalence-dependent retraction theorem. The construction does not assert that arbitrary higher coherent structures are definable via finite coherence data. It is specific to a known retraction and a splittable idempotent.

## Local comparison

The inverse sequence is an established example of generating coherent structure from restricted finite data, but only because the coherence theorem and retraction are proved. Our comparison-fibrancy tower has different inputs, equalities, and extension conditions. Neither a splitting theorem nor an equivalence with these idempotent structures has been proved for it. Especially distinguish (i) existence of some coherent extension, (ii) recovery of lower chosen data, and (iii) recovery of all given higher witnesses. This is a useful audit distinction, not a proposal to resume research. Next: inspect the Coq formalisation and reconstruct the counterexamples in §§4 and 8.
