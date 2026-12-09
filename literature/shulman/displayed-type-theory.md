# Displayed Type Theory and Semi-Simplicial Types

Astra Kolomatskaia and Michael Shulman, [arXiv:2311.18781v2](https://arxiv.org/pdf/2311.18781v2), 1 February 2024; published in MSCS 35 (2025), e34, [DOI](https://doi.org/10.1017/S096012952510025X). Reading 8 December 2026: abstract, selected passages of §§3.2–3.4 and 4.5 (preprint pp. 31–38, 80–90); Theorems 4.40–41 sampled. The journal-version full text could not be opened; theorem numbering below refers to v2. Screenshot request failed, extracted PDF text inspected. Not a full syntax or model reconstruction.

## 1. Unary display and the corecursor

dTT is multimodal, with discrete and simplicial modes; the latter is modeled by Reedy-fibrant augmented semi-simplicial diagrams. At the simplicial mode a display A^d(a) is a type over an element a:A. The corresponding dependent action on a map g sends a displayed argument to a displayed result. In contrast to binary bridge parametricity, there is only one given base element. Modal guarding is part of the syntax; it cannot be dropped from the formal rules.

For the indexed displayed coinductive type in §3.3, suppress the modal context and telescope notation. Data are a parameter telescope Φ, A(φ), B(φ,a), and σ(φ,a,b):Φ^d(φ). Write C(φ)=dCoind[Φ,A,B,σ](φ). Its two observations are

    head(x): A(φ)
    tail(x,b): C^d(φ,σ(φ,head(x),b),x).

The recursive output is displayed over x, rather than an ordinary new element of C. To corecurse from a telescope Υ, provide

    ζ : Υ → Φ
    h(u) : A(ζ(u))
    τ(u,b) : Υ^d(u)
    ζ^d(u,τ(u,b)) ≡ σ(ζ(u),h(u),b).

The last equation is required judgementally; it is not an arbitrary propositional witness. For g=corec, head(g(u))≡h(u), tail(g(u),b)≡g^d(u,τ(u,b)). SST is obtained with trivial Φ, A=Type_ℓ and B(X)=El(X); its Z and S are the two observations.

The attempted general corecursor into SST^d in §3.2 has an index-order mismatch. Since this version of dTT lacks symmetries, it does not introduce a general such corecursor by pretending these indices coincide. Instead it gives rules for observations of iterated displayed corecursor terms. This is an explicit design restriction, not an impossibility theorem for symmetric theories.

## 2. Semantic construction (§4.5)

The categorical mechanism is terminality for a *copointed* endofunctor F with ε:F⇒Id. A coalgebra c:X→FX must satisfy ε_X c=id_X. Theorem 4.45 uses a category with fibrations and inverse ω-limits of fibrations, a Quillen pre-fibration copointing (in particular its gap map for a fibration is a fibration), and preservation of these limits by F.

Let X_0=1, X_1=F1, x_1=id and g_1=ε_1. For n≥1 set

    X_(n+1) = X_n ×_(X_n ×_(X_(n-1)) F X_(n-1)) F X_n.

The two maps into the base are (id,x_n) and (ε_Xn,Fg_n). Writing g_(n+1),x_(n+1) for the projections yields

    ε_Xn x_(n+1) = g_(n+1)
    Fg_n x_(n+1) = x_n g_(n+1).

The gap-map hypothesis ensures g_(n+1) is a fibration. Preservation of the limit gives x∞:X∞→FX∞ satisfying the copoint equation. For a coalgebra y:Y→FY, define h_0 uniquely and h_(n+1) by the pullback using (h_n,Fh_n y). These are compatible by naturality and the inductive equations. Their limit is the unique coalgebra map. This reconstructs the argument of Theorem 4.45 at the level of its universal properties.

In §4.5.2 the display polynomial gives a copointed endofunctor X↦(X | FX), where the extension FX over φ,x consists of a:A(φ) and a function assigning an element of X^d over x along σ(φ,a,b) to every b:B(φ,a). The weakening projection is ε. Lemma 4.47 proves the gap-map condition by decomposing the display of an extended telescope; Lemma 4.49 uses preservation of inverse limits by display. A single type represents the limiting infinite telescope under the model's representability assumption. Theorem 4.54 extends terminality to generalized coalgebras; §4.5.4 applies that result to the syntactic corecursor data (ζ,h,τ). The displayed action g^d on τ is well-typed by the last equation in §1. Section 4.5.5 then compares SST with the classical diagram classifier; detailed comparison proof not audited here.

## 3. Relevance and limitations

This is a concrete semantic precedent for organizing infinite higher structure by finite approximations with coherent restriction maps. Neither a bare inverse limit nor a sequence of individually inhabited approximations is the theorem: the copoint equation, gap maps, limit preservation, and representability matter.

The existing local boundary tower is not identified with this tower. dTT uses unary display and its specific modal/semantic hypotheses; HOTT uses binary bridges and symmetries. Applying this theorem to the five-field isFibrant signature or our ClosedLiftPresentation would require a separately established endofunctor, fibrations, gap maps, preservation and interpretation of the corecursor. No such theorem has been established in this reading. Semantic existence and corecursor equations in a model are not normalization or a native universe transport algorithm.

Next reading: §2 modal and display rules, §§4.1–4.4 décalage and display model, and §4.5.5 classifier comparison. Consult the journal version before citing theorem numbers for publication.
