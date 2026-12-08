# Internal parametricity: technical reconstruction

Source: Altenkirch, Chamoun, Kaposi and Shulman, [POPL 2024, arXiv v2](https://arxiv.org/html/2307.06448v2). Read on 8 December 2026. Second pass: selected parts of §§1–6, especially figures 2–3, Definitions 3.1–3.3, Problems 3.5 and 3.7, §4, Definition 5.1, displayed-model construction, Problem 5.3 and Theorem 5.4. This is a mathematical reading note, not a complete transcription, independent verification of every equation, or mechanisation. In the notation below P denotes the global dimension endomorphism written ∀ by the authors; E denotes the local ∀. The paper's Eq is extensional equality, not the intended higher HOTT identity.

## 1. Core and dimension algebra (§§2, 3)

Definition 3.1 uses a finite-limit category with families with strict democracy K: a context is represented by a closed type, and substitutions into that context are terms of that type. The core includes unit, dependent sum and product, extensional Eq with reflection and uniqueness, universes à la Coquand (indices suppressed in the paper), and Bool. This matters for the isomorphism in §4; arbitrary CwFs without democracy are not covered by the same construction without further work.

P strictly preserves the finite-limit CwF structure and K; its action is defined on Con, Sub, Ty, Tm. It is not assumed to strictly preserve Pi or U. P preserves Bool strictly. For a context X, k_X:PX→X (two choices), R_X:X→PX and S_X:P²X→P²X are natural transformations. Suppressing the subscript X and writing juxtaposition as whiskering, the five equations in Definition 3.2 become

    k R = id
    (k P) S = P k
    S (R P) = P R
    S S = id
    (S P)(P S)(S P) = (P S)(S P)(P S)

The last three express degeneracy transport by transposition, involutivity and the braid law. Distant swaps commute by naturality: disjoint whiskerings of the same natural transformation can be interchanged. Thus these generate symmetric-group actions on P^n.

Our elementary reconstruction of the danger of identifying the degeneracies: apply k_P to R_P = P R. The left side is id_P; by naturality the right side is R k. For both k=0,1 we obtain R k=id_P. Composing the two equations with the other face gives k_0=k_1 (using k_i R=id). This would collapse every span's endpoints. In the paper §1 the authors instead expand the external relational universe translation and show the proposed identification conflicts with Pi injectivity. The elementary argument above concerns the global natural-transformation laws and is not a substitute for that argument.

## 2. Local syntax (§2, Figure 3)

Within a fixed context, E A has two maps k_A to A; R_A:A→E A, and S_A:E² A→E² A. For a dependent type B over A, Ed(x.B)(a₂) is over a₂:E A. A term x:A⊢t:B gives apd(x.t)(a₂):Ed(x.B)(a₂). The nondependent version ap is functorial. The dependent version of k can be derived using Sigma. The equations separate functoriality, constant families, naturality of k/R/S, dimension equations, and type-former equations. R_A(a) is obtained by applying ap to the constant map from unit with argument tt (§2.1).

The apex is a span, not necessarily a family over its endpoints by definition. A dependent span of functions contains both endpoint functions t_k and an apex function t acting on a related input y₂. Its boundary compatibility is

    k_B(apex application at y₂) = t_k(k_A(y₂))

where the symbols A/B abbreviate the corresponding dependent domain/codomain families, and endpoints of the parameter span must be substituted. The paper's mk∀Π is inverse to extracting the endpoints and apex action from a function span. Its two beta equations and eta equation constitute an isomorphism, not a judgemental equality of the two type expressions.

A span of universe codes determines endpoint types, apex type and the two legs. unspan constructs a code span from that data; projection after unspan returns the input triple. The reverse roundtrip is deliberately NOT part of the theory (Def. 3.2). This distinction between section and inverse is crucial when comparing later universe projections.

Sigma and Eq are preserved pointwise (with dependent reindexing); Boolean constructors and elimination have strict preservation. The Eq rule concerns the core extensional equality only.

## 3. The cube model (§3)

Definition 3.3 presents the BCH cube category by dimension extension suc, faces k, degeneracy R and symmetry S, with contravariant counterparts of the above equations. P on presheaves is precomposition by suc:

    (PX)(I) = X(1+I).

The presheaf actions of faces, degeneracy and symmetry are restrictions. The universe at I consists of types over the representable y I; interpretation of a code uses its value on the identity. Problem 3.5 decomposes maps to a cube with one marked target axis: the axis is either a constant face or supplied by a unique source axis. This is where the semicartesian (not cartesian) geometry matters. Problem 3.7 uses that split to define mk∀Π by endpoint evaluation or apex evaluation, and unspan by using endpoint types or the apex type. Restriction from the apex case to a face uses the corresponding leg; within the same case it uses ordinary restriction. The proof explicitly explains why an arbitrary type over a shifted representable is not recovered by taking its span and reconstructing it (missing universe eta).

## 4. Two presentations of syntax (§4)

Let p be context projection and q the last variable. Starting from the global model, the local operations are

    E A = (P A)[R_Γ]
    Ed B = (P B)[R_Γ ↑]
    apd t = (P t)[R_Γ ↑]

where ↑ denotes the lifted substitution into extended contexts. Conversely, strict democracy represents Γ by KΓ. Build PΓ inductively by context extension and simultaneously build the comparison

    c_Γ : PΓ ≅ (⋄ ▷ E(KΓ)).

For the empty context this is unit. For Γ▷A, Ed applied to the type A reindexed along the democratic representation determines the new last variable; c_Γ and Sigma assemble the comparison for the extended context. Transport the local operations along this comparison to define global actions on substitutions, types and terms. Naturality is proved simultaneously with the action on substitutions. Section 4.3 checks both roundtrips on the nine operators; for the reconstructed global P, the context/substitution action requires induction. Section 4.4 uses initiality to obtain mutually inverse syntax morphisms α:local→global and β:global→local, both fixing the core. (The direction phrase in §5.4 is inconsistent with its displayed application of α; use the explicit definitions in §4.4.)

## 5. Canonicity (§5)

This is logical-predicate gluing along a weak morphism, not simply existence of a presheaf model.

Definition 5.1: F preserves substitutions strictly, empty context and context extension up to isomorphism, and P,k,R,S strictly. Comparison maps for other core structure suffice; F need not preserve Pi or the universe by isomorphism.

For each Γ, a displayed context is a type Γ• over FΓ. A displayed type A• is a family over γ:FΓ, γ•:Γ•(γ), a:FA(γ). A displayed term is a witness of that predicate on Ft. The displayed Pi quantifies over an input and its predicate witness; the displayed universe consists of predicates. For Bool, in context (γ,γ•), use the predicate on b:F Bool

    Bool•(b) = Σ(c:Bool). Eq(F_Bool^(-1)(c), b).

F_Bool^(-1) is the comparison from Bool to F Bool obtained using Boolean elimination, not an assumption of an inverse isomorphism. The extra dimension operations lift because F strictly preserves their structure. The displayed mk∀Π and unspan clauses use the corresponding target operations with comparison maps; those detailed typings have been sampled but not individually verified here.

Problem 5.3 uses a particular weak morphism G from syntax to BCH presheaves, the cubical nerve. At dimension I:

    GΓ(I) = Sub(⋄,P^I Γ)
    GA(I,γ) = Tm(⋄,(P^I A)[γ])
    Gt(I,γ) = (P^I t)[γ].

Restrictions come from the syntactic interpretation of a cube morphism f, reversing its direction. The interpretation is defined on the generators and respects their relations; this gives presheaf functoriality. Strict preservation of P follows by unfolding dimension extension. For example G(PΓ)(I)=GΓ(1+I); the corresponding equation on restrictions follows from interpreting suc f as f at PΓ. Strict preservation of faces, R, S follows from the interpretation of the generators.

Glue along G. Induction on initial syntax supplies t• for each term. In particular for a closed Boolean t, evaluate the displayed witness at dimension zero and the identity substitution of the empty context, with unit predicate witness. It returns a metatheoretic Boolean b and syntactic equality between t and the corresponding Boolean constructor. This is Theorem 5.4 for global syntax. Transfer to local by β α=id and the fact that β fixes Bool and its constructors.

Proof dependencies: dimension equations → interpretation of cube morphisms → weak morphism G; presheaf model + G → displayed gluing; initiality → global canonicity; syntax isomorphism → local canonicity. There is no normalization algorithm or decidable equality theorem in that chain.

## 6. Consequences and next reading

The authors explicitly separate indexed bridges, Reedy fibrancy, strictification, Kan fibrancy, higher inductive/coinductive types and normalization as further work (§6). The current paper's unspan roundtrip should not be conflated with the later fibrant universe identity retraction, nor its core Eq with inner HOTT identity. Canonicity at Bool does not establish univalent universe computation.

For the next source reconstruction: determine how higher codata internalise the slice right adjoint in Shulman's HOTT presentations and upstream definitions. Separately study the mathematical adjunction and its role in the classifier. A faithful reconstruction of the 2024 model could be useful later, but no new proof increment is proposed or authorised here. Existing local proof sources remain unchanged.
