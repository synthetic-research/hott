# Relative contraction and a boundary-lifting theorem for indexed M-types

9 December 2026. Owner-requested bounded proof follow-up to [ordinary lifting](ORDINARY-LIFTING.md). Hypothesis: a coherent contraction of complete branch-witness fibres survives relative formation and can support a corrected higher lifting principle. Relevance: distinguish a defect in the proposed universal comparison from a defect in coinductive computation, without resuming native universe research. Stop after proving closure and giving a precise semantic repair or identifying its missing hypotheses.

## 1. Relative closure of complete contractions

Existing accepted source [contraction.ny](../fibrancy/foundations/contraction.ny), declarations contr_bridge and contr_pair_bridge, is directly applicable. Given endpoint configurations (including related label witnesses), endpoint target branches c0,c1, and their relative branch c2, let

    V_i(c_i) = Σ(b_i:B_i).R_i(b_i,c_i)   (i=0,1)
    V_2(c_2;b0,r0,b1,r1)
      = Σ(b2:B_2(b0,b1)).R_2(b2,c2;r0,r1).

Here the subscripts 0,1 designate the two faces of a *new* observation dimension, not the source/target of the original comparison. Each B_i and R_i is already the source branch type and branch correspondence at that face. If H is a uniform contraction of V(c) in the full parameter context, its higher action gives

    H_2 : Br Contr (rel Pair B_2 R_2) H_0 H_1

with the family R_2 specialized to c2 and all related parameters. Apply contr_pair_bridge to H_0,H_1,H_2 and the two full endpoints (b0,r0),(b1,r1). Its output is Contr(V_2). The proof transports the relative centre back along endpoint contraction equalities and eliminates the higher equality witness to contract an arbitrary relative pair. The final repacking by projections is justified by the record conversion used in that existing declaration. Repeating higher action on the uniform construction gives the same conclusion at every finite relative depth. This is an application of the existing higher-rule lemma, not a new normalization theorem or a freshly checked indexed declaration.

Two qualifications: (a) two isolated contractions do not give H_2; a relation between two singleton types can have empty relative fibre. (b) the hypotheses must hold at every relevant label witness, not only at the label pairs chosen by a particular forward map: an arbitrary comparison boundary already contains its own label witnesses. For two-sided lifting require contractions of both full branch fibres in those contexts. In extensional semantics these are equivalently isomorphisms of both projections of the total branch-witness object to the two pulled-back branch objects. Since pullback and the presheaf dimension shift preserve isomorphisms and finite limits, relative branch projections obtained by fixing boundary data remain isomorphisms. This semantic argument needs no higher matching axiom.

## 2. The remaining native obstacle is real

Reopened [upstream bisim.ny, 540–715](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L540-L715) and [716–836](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L716-L836). The former defines 𝕄_code_spec, 𝕄_encode, 𝕄_decode and Id_𝕄_iso. Both inverse laws of the latter rely on explicit axioms 𝕄_ext and refl_𝕄_ext (coinductive outer extensionality at ordinary and relative types). The latter source proposes the recursive higher isBisim field with holes. These are not consequences of branch-fibre contraction. A native construction would also need a coherent comparison of the bridge of the *comparison* M-type with the M-type of the relative comparison specification, with the full fixed boundary and all dependent transitions retained. Isomorphisms at individual carriers alone do not establish such coherence or justify corecursive transport. See the pinned [higher-codata documentation](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/higher-types.rst). We do not import those axioms or assert a native proof.

The following semantic theorem avoids the need to identify a native bridge code. Instead it provides extensions of *actual prescribed boundary trees and comparison witnesses* in an ordinary presheaf category.

## 3. The combined specification

Work in a presheaf topos E (in particular BCH presheaves); extensional internal equality, ordinary indexed polynomial coalgebras, sufficient size bounds. Use the notation of the previous note: source and target specifications (I_i,A_i,B_i,k_i), related indices U=Σ(i:I0).Σ(j:I1).Q(i,j), with projections q_i:U→I_i. Over u=(i,j,w):U put

    A_E(u) = Σ(a0:A0(i)).Σ(a1:A1(j)).L(u,a0,a1)
    B_E(u,a) = Σ(b:B0(i,a0)).Σ(c:B1(j,a1)).R(u,a,b,c)
    k_E(u,a,(b,c,r)) = (k0(i,a0,b), k1(j,a1,c), k2(u,a,b,c,r)).

Here a includes the label witness. These form an indexed polynomial on E/U. Let A_i^U be the pullback of the total label object along q_i. Write ℓ_i:A_E→A_i^U for the label projection. Let π_i:B_E→B_i pulled back along the corresponding total label projection denote the complete branch projection.

Assumptions for direction i:
1. π_i is an isomorphism over the whole A_E, i.e. the full branch-witness fibre over every branch on side i is contractible (extensional setting).
2. ℓ_i has the right lifting property against all monomorphisms in E/U. Concretely: for any mono K→L over U, a chosen related label on K and a prescribed side-i label on L extending its projection, a related label on L extending both data exists. Use externally chosen lifts or countable dependent choice for the successive lifts below.

The second premise is stronger than a mere pointwise label selection. It is an explicit semantic hypothesis, not claimed to follow from raw higher isBisim. It can be restricted to a class of mono lifting problems closed under the pullbacks occurring below, provided the boundary problems of interest belong to that class.

## 4. Theorem: boundary extension for related trees

**Theorem.** Under the assumptions for direction i, the projection from the combined indexed final coalgebra M_E to q_i^*M_i has the right lifting property against every monomorphism over U. In particular, if both sides satisfy the assumptions, both tree projections admit boundary extensions with the other tree and complete comparison witness prescribed on the boundary.

### Proof

Let X_n (over U) and Y_n (over I_i) be the terminal sequences of the combined and side-i polynomials, respectively: X_0=1_U, X_(n+1)=P_E X_n, Y_0=1_I, Y_(n+1)=P_i Y_n. Write t^X_n,t^Y_n for their truncation maps. In expressions over U, Y_n denotes its pullback q_i^*Y_n. Because π_i is invertible, an X_(n+1)-node projects to its side-i label and, for each side-i branch, the projection of its child at the uniquely corresponding full branch triple. This defines compatible maps p_n:X_n→Y_n by induction. Compatibility uses q_i k_E=k_i on the projected label and branch.

We prove by induction that the relative truncation map

    m_n : X_(n+1) → X_n ×_(Y_n) Y_(n+1)

has the mono right lifting property in E/U.

Base n=0: X_1 and Y_1 are the total label objects over their indices, since the product of terminal fibres is terminal. Thus m_0 identifies with ℓ_i.

Step n>0: consider a mono K→L, an X_n-element on L, a Y_(n+1)-element on L projecting at depth n to the given X_n-element, and an X_(n+1)-element on K lifting both. Since n≥1 the entire related root label a is already given on L by X_n. Form the parameter object D over L consisting of complete branches at a, and equip it with the related successor index k_E:D→U. The prescribed X_n-tree gives an X_(n-1)-child on D. The Y_(n+1)-tree gives a Y_n-child on D by projecting the branch; the two children have the compatibility required by m_(n-1), since the original depth-n projections agree. The prescribed X_(n+1)-tree over K gives an X_n-child over K×_L D. The arrow K×_L D→D is a mono over U (both use the successor index). By the induction hypothesis for m_(n-1), extend that child to D. The given root label and this dependent family of children form an X_(n+1)-element over L. It truncates to the given X_n, projects to the given Y_(n+1), and restricts to the prescribed lift over K. Equality of the child families is extensional equality of morphisms. This proves the step.

The polynomials preserve limits of inverse omega sequences: at a fixed index, a compatible chain in their values has one common label, and then a compatible chain of children at each of its fixed branches. Taking the limit of each child chain identifies this object with the polynomial applied to the limit. This is also the categorical fact that the dependent sum over a fixed label object preserves connected limits in slices, and dependent product and pullback preserve limits. The terminal sequence limits are consequently final coalgebras: the shift of the sequence has the same limit, giving its coalgebra structure; for any coalgebra the finite-depth unfolding maps form a cone, yielding a unique coalgebra morphism by the limit universal property. Pullback q_i^* preserves the limits.

Given now K↪L, y:L→q_i^*M_i and z:K→M_E projecting to y|K, start with the unique depth-zero extension. At each step apply m_n to the extension at depth n, the prescribed truncation of y at depth n+1, and the depth n+1 truncation of z. The resulting sequence of extensions is compatible by construction, including its restriction to K. Its limit x:L→M_E projects to y and restricts to z. This is the required lift. □

### 4.1 Why this is the comparison of the original two trees

When both π_i are isomorphisms, finality gives both maps T_i:M_E→q_i^*M_i as above. Define the comparison index object Z over U by tuples (u,x0,x1) with x_i:M_i(q_i u). Regard M_E as an object over Z by the map (u,T_0,T_1), equivalently the family W(u,x0,x1) of its fibres there.

The combined root label gives W a comparison label of precisely the type L(u,recv x0,recv x1), since T_i are coalgebra maps. For a complete branch triple the child of M_E projects to the corresponding x0 and x1 children: each π_i is invertible, so the branch used to define T_i at the projected branch is exactly the original triple. Thus W has a corr_M_spec coalgebra.

Conversely any corr_M_spec coalgebra H over Z forgets to a combined coalgebra over U. Its given tree projections are compatible with the two side-i coalgebra structures (use the inverse branch projections). The unique map H→M_E over U commutes with the given projections to M_i by finality of M_i. Hence it lies over Z and is a comparison coalgebra map to W. Any comparison coalgebra map is in particular a combined coalgebra map; uniqueness follows from finality of M_E. This proves W is final for the comparison polynomial. Consequently the family M_corr in the earlier note identifies with W by the unique final-coalgebra isomorphism, with its labels, branches and projections preserved. This argument applies in ordinary extensional semantics; it does not assert equality of Narya coinductive types or use its coinductive extensionality axioms.

### 4.2 Higher boundary interpretation

For BCH presheaves let ∂y[n]↪y[n] be the union of the proper face subobjects of the representable n-cube (empty at n=0). For a parameter object D, take the mono D×∂y[n]→D×y[n] with any related index map D×y[n]→U. The theorem extends a prescribed comparison on the *whole boundary* and a prescribed side-i tree on the full cube to a full combined tree. The other tree and comparison witness are recovered by the two projections and the isomorphism in 4.1. At n=1 this includes both endpoint witnesses and an arbitrary relative input. At larger n it retains all proper faces simultaneously, not just an independently chosen pair of opposite faces.

The lift is an actual presheaf morphism, hence natural under parameter substitutions in its domain. The theorem asserts existence for each such problem, not a chosen system of fillers equivariant under permutations of filling axes or stable under changing the whole problem. In particular we have not constructed a native isBisim term, interpreted all higher codata, or proved that the original raw higher label premise supplies the mono lifting premise. This is a sufficient semantic higher boundary-lifting theorem for a repaired interface, not a proof of the original proposal. The full-boundary existence assertion is stronger than independently proving one unrelated ordinary lift for each dimension.

## 5. Nontrivial positive example

Let K be the codiscrete Boolean presheaf from [the counterexample](PRESHEAF-COUNTEREXAMPLE.md), K(n)=Set({0,1}^n,Bool). Use terminal indices, common branch object D and diagonal branch relation; both branch projections are isomorphisms. Source labels are K, target labels terminal, and the label relation is constantly terminal. The combined label object is K, with projections id_K and K→1. The latter has the mono lifting property: a map of presheaves X→K is exactly a function X(0)→Bool (evaluate at vertices, and reconstruct by naturality), and any function on the vertex subset of a mono X↪Y extends by false on the complement, in classical Set. The theorem therefore applies in both directions. In contrast to the earlier obstruction, here K occurs in *labels*, not in a collapsing branch correspondence. The repair does not require all label correspondences to be outer equivalences.

## 6. Sources, status and stopping decision

Existing [POTT reading](../literature/altenkirch-et-al-2024-technical.md) and the primary paper [Internal parametricity, without an interval](https://arxiv.org/abs/2307.06448), whose abstract confirms its BCH presheaf model, motivate the relative setting. The HTML v2 was inaccessible on this pass; no new full-text theorem audit claimed. [Van den Berg–De Marchi, Non-well-founded trees in categories](https://arxiv.org/abs/math/0409158) and [indexed final coalgebra theorem](https://arxiv.org/abs/math/0508531) concern M-type existence; only their abstracts/publisher records were checked here. Section 4 proves the needed existence directly in the presheaf setting from the terminal sequence, rather than invoking a theorem with unverified hypotheses.

Positive result: coherent complete-pair contraction passes to relative fibres, and a repaired ordinary semantic interface with invertible branch projections and mono-lifting label projections has all-dimensional boundary extensions. Remaining native gaps: label-premise comparison, coherent choice and higher-codata interpretation, upstream extensionality axioms, productive corecursion and consistent level discipline. These written proofs are not mechanically checked and have no established novelty. No native proof source or manifest changes. No further increment or resumption of foundational research.

## Label premise follow-up

[Ordered and equivariant lifting](ORDERED-AND-EQUIVARIANT.md) proves that explicit ordered recursive relative choices give representable boundary extensions, but even natural choices in unmarked parameters need not imply mono lifting. A 2-coskeletal example has two swapped fillers for an invariant square boundary, neither fixed. In classical semicartesian presheaves, quotient-boundary lifting for all stabilizer subgroups is equivalent to mono lifting; equivariant chosen matching sections suffice. This settles the stronger premise comparison in the explicit semantic interface, not native isBisim nonderivability or necessity of mono lifting for all possible repairs. The theorem in §4 is unchanged.

## Weaker ordered preservation theorem

[Ordered M-type preservation](ORDERED-M-TYPE-PRESERVATION.md) removes the mono-lifting premise for the explicit ordered interface. The marked pullback lemma extends natural matching sections to dependent child domains marked by a map to y[n]. Induction on relative truncation maps constructs selected lifts, and their compatible limit supplies natural ordered matching sections for the tree projections. No additional choice of fillers or equivariance is needed. The stronger theorem above remains valid but is unnecessary for this ordered conclusion.
