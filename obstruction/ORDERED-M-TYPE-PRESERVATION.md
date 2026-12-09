# Indexed M-types preserve ordered relative matching sections

9 December 2026. Owner-approved follow-up to [ordered versus equivariant lifting](ORDERED-AND-EQUIVARIANT.md). Hypothesis: invertible complete branch projections and natural ordered label matching sections suffice for natural ordered tree matching sections, without equivariance or all-mono lifting. Relevance: recover the explicit semantic analogue of the intended higher indexed comparison with a stronger branch premise but the original ordered label interface. Stop after proving preservation or finding a counterexample. No native universe research or numbered checkpoint.

## 1. Setting and sources

Use the binary semicartesian presheaf category E from the previous note. A cube substitution J→I assigns each target axis a constant or a distinct source variable. No diagonal reuse. All presheaves and limits are in sufficiently large ordinary set universes. For f:E0→A over U, write

    d_n(f): P^n E0 → M_n E0 ×_(M_n A) P^n A,

where P^n X(m)=X(n+m) and M_n records the compatible restrictions to the faces in the first n ordered axes, with m arbitrary parameter dimensions. For n=0 the matching map is f itself. Assume sections s_n of these maps natural in all parameter substitutions. A section need not commute with permutations of the n marked axes; an ordered tuple of axes is part of the input convention. The base map to U is fixed by the prescribed A input.

Primary-source check: reopened the author/publisher PDF of [Altenkirch–Chamoun–Kaposi–Shulman, Internal Parametricity, without an Interval](https://nottingham-repository.worktribe.com/OutputFile/39991021), Problem 3.5 on printed p.18 and the application to mk∀Π on pp.19–20. Its case split on a marked target axis (constant or source variable) is the relevant geometric mechanism; iterate it for n ordered axes below. PDF screenshot retrieval failed; text accessible. Also consulted [Effective Kan Fibrations for W-Types in Homotopy Type Theory](https://doi.org/10.4230/LIPIcs.TYPES.2024.8), §§3.2–3.3 and Theorem 38: M-types of a polynomial with effective Kan-fibrant branch map between effective Kan complexes are effective Kan complexes in simplicial sets, using the limit of the terminal sequence. This is related preservation mathematics but concerns a different filling interface, not the ordered full-boundary sections or comparative indexed projection considered here. No novelty claim.

Reopened [upstream correspondence and unfinished M_bisim](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L716-L836), [local indexed reproduction](tests/indexed.ny), [local raw isBisim](tests/hereditary.ny) and [pinned higher-codata documentation](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/higher-types.rst). The original .B premise is only raw higher bisimulation, which does not imply the complete-branch isomorphisms used below; earlier counterexamples remain valid. The .A premise is represented here by the natural ordered sections in the explicit semantic interface, including the full index parameters. No proof that arbitrary native terms have this interpretation.

## 2. Marked pullback extension lemma

For any presheaf D with a map λ:D→y[n], define

    D∂ = D ×_(y[n]) ∂y[n].

A map f:E0→A with the specified section s_n admits a selected lift against D∂→D for every such marked D. This operation is natural under pullback of the lifting problem along any map D'→D over y[n], and over U when f and the lifting problem lie over U. Only s_n is needed for fixed n.

Proof. Given v:D→A and u:D∂→E0 with fu=v|D∂, construct w:D→E0 as follows. For x∈D(k), λ(x) is a substitution k→n.

* If any marked target axis is constant, λ(x) lies in ∂y[n](k). Then x belongs to D∂(k), and set w(x)=u(x).
* Otherwise all n target axes come from distinct source variables. Let ρ:n+p→k, p=k−n, be the permutation that puts those source axes first in the order of the n marked target axes and the remaining axes in their original order. Thus λ(x)ρ is the projection n+p→n. Write x'=D(ρ)(x). Its restrictions to all 2n marked faces lie in D∂; applying u to them gives compatible marked boundary data in E0, with prescribed full image v(x') in A. Apply s_n at parameter dimension p and transport the resulting element back along ρ⁻¹. This defines w(x).

For n=0 the boundary is empty, the second case applies with ρ the identity, and w=s_0 v. The lifting equations in general follow from the section law and the boundary clause.

Naturality: take θ:l→k. If λ(x) has a constant, λ(x)θ still has that constant; use naturality of u. If λ(x) has no constants but λ(x)θ does, θ factors through one of the relevant faces of the reordered cube; the chosen filler restricts to the specified u there, and naturality of u handles the rest of θ. If both have no constants, the marked variables survive as distinct variables. After putting the marked axes first in both cubes, θ has the form id_n+θ_param: the other target axes cannot reuse any of the marked source variables. Naturality of s_n under θ_param proves the desired equation. These exhaust all possibilities. Independence of the arbitrary order of the remaining axes also follows from parameter naturality. The construction depends only on the given λ(x), v(x) and restrictions of u along the marked faces, so a map D'→D over y[n] commutes with it exactly. If the problem lies over U, w has the required base map because fw=v and f is over U. □

This is the key extra lemma. It handles the child-domain pullbacks of the previous mono proof without upgrading ordered sections to all-mono lifting. Conversely, such chosen marked pullback lifts, natural in D over y[n], yield s_n by taking D=y[n+m] with the projection to y[n] and varying m. The marked boundary pullback is the union of the faces in the n distinguished dimensions. This is not the cartesian product y[n]×y[m] in the semicartesian category.

In particular the arbitrary presheaf D may have cells with symmetry, but an interior cell's marked map labels its n distinct axes. A stabilizer of that cell must preserve those marked variables individually. Naturality in the unmarked variables handles the remaining symmetries. This does not imply lifting a quotient-boundary problem whose marked axes are forgotten by quotienting.

## 3. Preservation theorem

Use the combined index U, label object A_E, complete branch object B_E and transitions from [higher lifting](HIGHER-LIFTING.md) §3. For side i, let q_i:U→I_i, ℓ_i:A_E→q_i^*A_i and π_i:B_E→ℓ_i^*(q_i^*B_i) (the latter is the branch map over the combined label object). Assume π_i is an isomorphism and ℓ_i has natural sections of every ordered matching map. Then the tree projection

    T_i : M_E → q_i^*M_i

has natural sections of every ordered matching map. More explicitly, it has selected marked pullback extensions as in §2, natural under maps of the marked lifting problems. If both sides satisfy these hypotheses, the two projections of the total comparison span have these operations.

### Proof

Fix i and abbreviate Y_r=q_i^*(P_i^r 1_{I_i}), X_r=P_E^r 1_U, where P_i and P_E are the indexed polynomial endofunctors (not dimension shift). Depth r denotes observation depth; n below denotes filling dimension. Use the compatible projection maps p_r:X_r→Y_r constructed in HIGHER-LIFTING §4 by unique complete branch reindexing. Write t^X_r:X_(r+1)→X_r and similarly t^Y_r. The relative truncation map is

    m_r:X_(r+1) → X_r ×_(Y_r) Y_(r+1).

For each n, we construct chosen lifting operations for m_r against every marked pullback inclusion D∂→D as in §2, in the slice over U, natural under maps of these problems. This is induction on r, uniformly in n.

Base: m_0=ℓ_i since the depth-zero approximation is terminal. Apply the marked pullback lemma to ℓ_i with s_n.

Step: suppose the operation for m_(r−1) is given, r≥1. A lifting problem consists of a related depth-r tree x on D, a projected depth-(r+1) tree y on D, with p_r x=t^Y_r y, and a compatible related depth-(r+1) tree z on D∂. The related root label a is already fixed over all of D by x. Form the total complete branch object B_D over D by pulling back B_E along a. Give B_D the marking map λ_B:B_D→D→y[n]. Its prescribed boundary is exactly

    (B_D)∂ = B_D ×_D D∂,

by the associativity of pullbacks. Its map to U for the following child problem is the combined successor index k_E, not the root index. All given data reindex to these successor indices via the transition equations.

At each complete branch, x supplies a related depth-(r−1) child; y supplies a projected depth-r child at the projected branch. They agree at depth r−1 because p_r x=t^Y_r y. On (B_D)∂ the corresponding depth-r related child is supplied by z. This is a marked lifting problem for m_(r−1). Apply its chosen operation on B_D with λ_B. It gives a related depth-r child family defined naturally on the entire B_D. Together with the fixed root label this is the desired related depth-(r+1) tree on D, by the polynomial formula for X_(r+1).

The output truncates to x, restricts to z, and projects to y. For the last equality, every projected branch comes from exactly one complete branch since π_i is invertible; the child lifting equations therefore specify all projected children. Naturality of this construction in D follows from pullback of branch domains, the naturality of the preceding lifting operation and the naturality of inverse branch projection. No choice of an arbitrary filler on the child-domain inclusion is used. This completes the induction.

For the full tree, give y:D→q_i^*M_i and z:D∂→M_E with T_i z=y|D∂. Start with the unique depth-zero map x_0. Recursively apply the specified lift of m_r to x_r, the depth-(r+1) truncation of y, and the depth-(r+1) truncation of z. It produces x_(r+1) with t^X_r x_(r+1)=x_r, and the exact boundary and projection equations. The sequence is defined by ordinary recursion on r from the supplied operations. No countable dependent choice of fillers is needed here.

The terminal sequence limits are final coalgebras: pullbacks and dependent products preserve limits, and dependent sums along a fixed map preserve connected limits. Thus each indexed polynomial preserves its inverse omega-chain limit. The shifted chain has the same limit and gives the coalgebra structure; every coalgebra has the unique cone given by its finite unfoldings. The compatible x_r assemble to the required x:D→M_E. Naturality in maps of marked problems follows by induction on every finite approximation and uniqueness of the map into the limit. In particular varying D=y[n+m] over m gives a natural section of d_n(T_i). □

## 4. Comparison object and recursive relative meaning

When both π_i are isomorphisms, HIGHER-LIFTING §4.1 proves that the fibre of (T_0,T_1) at prescribed endpoint trees is final for the ordinary comparison polynomial corr_M_spec. Its proof uses finality over the total index object (u,x0,x1), not native equality of codata. Therefore the two ordered section families just constructed are ordered lifting operations for the actual ordinary comparison span: they supply an opposite tree and complete comparison witness, fixing both on every prescribed face. The next relative operation uses one more distinguished axis and the already fixed opposite faces. Since all higher matching sections are defined uniformly in unmarked parameters, this supplies the recursively iterated relative interface of ORDERED-AND-EQUIVARIANT §1 under that explicit interpretation.

This does not assert order independence, equivariance under permuting filling axes, or all-mono lifting. Nor does it interpret native higher coinductive syntax, prove that every raw native .A inhabitant supplies the section family, or replace the native encode/decode outer extensionality axioms. It is a sufficient repaired theorem in ordinary BCH presheaves. No index bisimulation is needed: the map to the full related index U is part of each prescribed input, including all its relative components.

## 5. Strictly weaker than the all-mono theorem, including nontrivial trees

Let X be the 2-coskeletal presheaf of ORDERED-AND-EQUIVARIANT §2, with natural ordered sections X→1 but no invariant filler of the all-e square. Use terminal indices, source labels X and target labels 1, constant terminal label correspondence, and singleton branch types with diagonal branch witnesses. Both complete branch projections are isomorphisms and both label projections have the ordered sections (id_X and X→1).

The combined final coalgebra is the stream object X^N (countable product, N the constant natural-number object). Its projection to the terminal target tree has all natural ordered matching sections by the theorem. Yet X is a retract of X^N via constant stream and root evaluation. If X^N→1 had the all-mono lifting property, so would X→1 by composing a lifting problem with the constant stream map and evaluating the lifted stream at its root. This contradicts the quotient-square example. Thus the weaker theorem covers instances excluded by the stronger one, even with genuinely infinite tree depth; it does not merely rephrase the mono theorem.

## 6. Outcome and remaining obligations

The hypothesis is established at the stated semantic level. The earlier equivariance obstruction does not prevent M-type preservation of natural ordered matching sections: the marked pullback lemma is sufficient for the dependent child construction. The corrected branch premise is stronger than raw bisimulation, but no strengthening of the explicit ordered label premise to mono lifting is required. The mathematical result does not prove native higher syntax soundness, stratification, productivity, independence from native coinductive extensionality axioms, or computational univalence. Written proof, not independently mechanized; no novelty claim. No native proof sources, tests or manifest modified. Stop this increment here.

## Signature-level interpretation follow-up

[isBisim semantics](ISBISIM-SEMANTICS.md) constructs the higher signature as a final coalgebra of an endofunctor on the slice of span codes using the right adjoint to dimension shift. Its terms identify naturally with ordered matching sections, and the ordinary M-type relative code is identified by finite unfolding and the dependent-function span isomorphism. Thus the preservation theorem gives a semantic isBisim term for the repaired branch premise. This is not a full native syntax soundness theorem.
