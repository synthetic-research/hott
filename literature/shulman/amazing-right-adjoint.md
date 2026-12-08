# The amazing right adjoint and fibrancy classifiers

8 December 2026. Sources: [CMU III](cmu-2022-iii.md), Shulman's [April 2026 slides](https://home.sandiego.edu/~shulman/papers/chapman-spring2026.pdf) pp. 33–35; Altenkirch et al. [2024 §3](../altenkirch-et-al-2024-technical.md); Licata, Orton, Pitts, Spitters, [Internal Universes in Models of Homotopy Type Theory, FSCD 2018, arXiv v4](https://arxiv.org/pdf/1801.07664), introduction, §§3–5, §6 and Remark 6.2 (selected theorem statements and proof construction). The screenshot request for 2018 p. 11 failed; the text was accessible. Mathematical reconstruction below is external category theory, not a Narya formalisation.

## 1. Right Kan extension

Let C be the small BCH cube category and s:C→C be dimension extension. On presheaves P=s* is precomposition by s^op. It preserves all small colimits and limits because they are pointwise. Its right adjoint Q=Ran_(s^op) exists in the set-valued presheaf category. By Yoneda and adjunction,

    QY(I) ≅ Nat(yI,QY) ≅ Nat(P(yI),Y).

This is our elementary categorical reconstruction from the dimension-shift model, not a quotation of a theorem in the HOTT paper. It exhibits the extra right adjoint without assuming an object-language interval or identifying the semicartesian cylinder with cartesian product.

For Γ in the presheaf category, P induces P_Γ on slices, mapping X→Γ to PX→PΓ. With unit η:Id→QP, the right adjoint on a map Y→PΓ is the pullback

    Q_Γ(Y) = Γ ×_(QPΓ) QY.

Indeed a map X→QY over η_Γ∘(X→Γ) corresponds by adjunction to PX→Y over PΓ. This proves the slice adjunction externally, up to the canonical pullback choices. It does not establish a judgementally stable internal dependent operation or smallness for arbitrary universes.

## 2. Why global matters

Theorem 3.1 of the 2018 paper rules out its proposed internal weak classifier for CCHM fibrations, using the family i↦(0=i), whose individual fibres admit fibrancy over the terminal object but whose family is not a fibration over I. The contradiction uses the internal code map with a free interval variable, and function extensionality to recover the whole family. Theorem 5.1 separately excludes an internal adjoint to the cartesian path exponential in the specified cubical setting. Do not generalise either result to all possible fibrancy notions or to BCH without verifying hypotheses.

Crisp contexts distinguish global variables from ordinary local variables. In the 2018 construction the adjunction is expressed on global maps, avoiding the offending use of free local variables. Narya's higher field context extension and its discrete modal annotations exhibit a related distinction (see [higher codata](higher-codata.md)), but this comparison does not prove equality of the two systems.

## 3. Classifier construction (Theorem 5.2)

The theorem assumes the paper's axioms (1)–(4), a tiny interval (Fig. 1, including universe-level preservation), and a chosen composition-structure family C over the path object P U0 of the raw universe. The construction is global in crisp type theory. Write E→V for the display map classifying elements of the universe in which C is valued, and c:PU0→V for C. The transpose c^#:U0→QV defines the pullback

    U_fib = U0 ×_(QV) QE.

A map Γ→U_fib over a given family A:Γ→U0 corresponds to a map PΓ→E over c∘PA, i.e. a choice of composition structure for each path of Γ. This proves the classifier mechanism; the paper further constructs code and El with both roundtrips as crisp equalities, using its stated axioms. The same construction works for non-cartesian shifts where the needed adjoint exists (Remark 6.2).

Crucial boundary: classification of fibrations is not fibrancy of the classifier, nor its univalence. Section 6 separates these additional proofs and axioms; it says the Agda-flat development was not yet complete. Do not interpret Theorem 5.2 alone as a full computational HoTT calculus.

## 4. Comparison to HOTT

The 2022 semantic tower iterates relative classification to demand closure under identity; the 2026 talk internalises transport/lift and relative-fibre closure using higher codata rather than an axiomatized modality. The external slice right adjoint explains why the property is specified over dimension-extended contexts. A fixed point or a terminal coalgebra of such a construction needs its own existence and coherence argument. A classifier in presheaves does not establish the computation rules of native HOTT.

Our local isFibrant and fixed-signature interpreter already use higher destructors. No equivalence has been established between the semantic classifier construction and the local comparison-diagonal-lift criterion. The 2018 theorems also do not imply either the impossibility or possibility of that criterion.

Next: read the displayed type theory paper's general class of displayed coinductives, then Shulman's strict-univalent-universes work and its fibred-structure/coherence machinery. The Riley tiny-object paper (arXiv:2403.01939) is identified for comparison, not read in full. No new mathematical research increment is opened.
