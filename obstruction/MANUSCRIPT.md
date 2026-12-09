# Higher bisimulation and indexed M-types in semicartesian cubical presheaves

Working manuscript, 10 December 2026. Not submitted or independently refereed. The mathematical claims below concern an extensional semantic fragment, not the soundness of the entire native calculus.

## Abstract

A proposed higher-bisimulation principle for indexed M-types requires related indices, labels and branches. Its comparison object requires children at every related branch pair and witness, whereas a selected transport of trees follows only selected partners. We give a finite-word obstruction and an indexed counterexample showing that uniqueness of branch endpoints does not resolve witness-dependent transitions. In semicartesian cubical presheaves we interpret the specific higher-bisimulation signature by a final coalgebra of a positive endofunctor using the right adjoint to dimension extension. Its sections are exactly natural ordered matching operations. We prove that these operations are preserved by indexed comparison M-types when both complete branch projections are isomorphisms. No equivariant choice of fillers is required. A two-coskeletal example separates ordered matching from lifting against all monomorphisms. The ordinary M-type bridge code is identified by finite unfoldings and extensional dependent-function decomposition. These results give a negative and a repaired positive theorem in a common semantic setting.

## 1. Motivation and scope

Shulman's experimental [fibrancy source](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L716-L836) contains a proposed indexed comparison construction. The target transport chooses a backward branch and witness; the comparison has to accept every related triple. The proposed proof is unfinished. We do not refute a published theorem. The question is which assumptions make that interface mathematically valid.

Our main theorem is about an ordinary presheaf category with extensional equality. It interprets the five-field signature at [lines 149–157](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L149-L157) and its positive state-coalgebra rule. It is not a complete soundness theorem for Narya, nor a statement of syntactic nonderivability in that system.

## 2. Ordinary obstruction

For types A,D write T(A,D) = List(D) → A. Root evaluation is at the empty word; the child at d is precomposition with cons(d). In Set or a presheaf topos, this is final for X ↦ A × X^D: the unique coalgebra map evaluates a label after traversing a finite word; the equations and uniqueness follow by induction and exponential extensionality.

Given R:B→C→U, let E = Σb:B.Σc:C.R(b,c), with projections p,q. A comparison of x:T(B,B) and y:T(B,C) is

$$
\operatorname{Cmp}(x,y)=\prod_{w:\operatorname{List}(E)}
\operatorname{Id}_B(x(\operatorname{map}(p,w)),y(\operatorname{map}(q,w))).
$$

In extensional semantics this is final for the ordinary indexed comparison polynomial: its empty-word witness is the root label, its child at e is restriction to words e::w. Any comparison coalgebra evaluates a witness along a finite word. The resulting map is unique by induction and extensional equality. For the following intensional argument only the displayed finite-word family is required.

**Proposition 2.1.** If B has an element, total forward lifting (a chosen y and comparison for every x) and the following factorization type are mutually derivable:

$$
\sum_{s:C\to B}\prod_{b,c} R(b,c)\to\operatorname{Id}_B(s(c),b).
$$

Proof. For necessity choose b_*:B and expose([])=b_*, expose(b::w)=b. Lift this tree to y and put s(c)=y([c]). Comparison at the singleton word [(b,c,r)] gives b=s(c); invert. For sufficiency set y(w)=x(map(s,w)). The supplied equalities, by finite list induction and two-argument congruence of cons, give map(p,w)=map(s,map(q,w)). Apply x. No choice, extensionality or corecursion is needed for these two maps. They need not be inverse. Without inhabitance, the exact mutual-derivability statement uses B→Factor(R); extract a factorization after receiving b_*, or obtain b_* from the root of an input tree. For B empty and C terminal the unqualified factorization statement would be false. □

With a selected source partner and its witness for every c, this is equivalent by maps to source-partner uniqueness. Necessity compares the two singleton observations using an exposing tree rooted at either competing source partner. This does not force uniqueness of relation witnesses.

**Example 2.2 (witness-dependent transitions).** Both index and branch types are terminal, both label types are Bool. The related index witness u ranges over Bool; the label correspondence is a_1=a_0 xor u. At every related label pair the single branch pair has witness type Bool, and the related transition is k_2(r)=r. Both branch endpoint partner conditions and both label bijections hold, and witnesses can be selected in both directions. At initial u=0 and the constantly zero source tree, a target's unique child must have label 0 by the branch witness 0 and label 1 by witness 1. No target works. This is a Set counterexample to endpoint uniqueness as a sufficient indexed hypothesis, not an assertion of higher bisimulation of that witness family.

## 3. Semicartesian presheaves and ordered matching

Let C have objects finite ordered lists of axes, and arrows m→n assigning each of n target axes a constant 0 or 1 or a distinct source axis. Composition is substitution. Work in E=Set^(C^op). Fix an inaccessible smallness bound κ in a larger ambient universe (or corresponding Grothendieck universes); all families used as codes have κ-small fibres. C has countably many objects and arrows. The presheaf limits, sums and products below preserve this smallness when indexed by small data.

Put PX(m)=X(1+m), preserving all limits and colimits by precomposition. For n distinguished axes followed by m unmarked parameters, let M_n X(m) be the compatible restrictions to all 2n marked faces; M_0 X=1. For f:E_0→A define

$$
d_n(f):P^nE_0\longrightarrow M_n E_0\times_{M_n A}P^n A .
$$

An ordered matching structure is a specified section of every d_n(f), natural in unmarked parameter substitutions. No equality of fillers for distinct orders of marked axes is imposed. Base contexts are carried by the full input; boundaries must agree over their restricted base. These are concatenated representable dimensions, not cartesian products of representables.

**Lemma 3.1 (marked pullbacks).** A section of d_n(f) gives a selected lift along D_∂→D for every λ:D→y[n], where D_∂=D×_{y[n]}∂y[n]. These lifts are natural in maps of marked problems.

Proof. At x∈D(k), if λ(x) contains a constant, use its prescribed boundary value. Otherwise λ(x):k→n selects n distinct variables. Permute k to put these first in their indicated order, apply the section at the remaining k−n parameters to the prescribed full image and the values at its 2n faces, and undo the permutation. If a further substitution kills a marked variable, the section's boundary equation and naturality of the prescribed boundary apply. If it preserves them, after reordering it is identity on the marked axes plus a parameter substitution, since no axis can be reused. Parameter naturality proves compatibility. The construction depends only on the element, its marking and the prescribed problem, so commutes with any map over y[n]. The section law guarantees the full projected value. A prescribed base is retained because f is over the base. For n=0 this is the ordinary section. Conversely take D=y[n+m] with its projection to y[n]; natural marked extensions recover d_n sections. □

**Lemma 3.2 (realization of spans).** Given a span A←E_0→B in E, there is a small family over y[1] whose two endpoint families and shifted apex recover this span. This assignment is functorial in span maps.

Proof. At λ:k→1, assign A(k) or B(k) if λ is the corresponding constant. If λ selects variable j, assign E_0(k−1), ordering the remaining variables as in k. A substitution between constant cases restricts in the same endpoint. Between variable cases it restricts in E_0 after deleting the selected variables. From a variable to a constant case, first project to the indicated endpoint and then restrict by the substitution on the remaining target axes. A constant cannot become a variable under substitution. Composition follows by functoriality of restrictions and naturality of the two projections; in the variable-to-variable case distinctness of variables ensures the induced parameter substitutions compose. Thus these are dependent presheaf families. Endpoint restriction gives A,B; restriction to marked identity and removing the mark gives E_0, with the given projections as its faces. A span map acts componentwise and respects each restriction case, proving functoriality. Apply this to total index, label and branch spans and their structural maps, including the transition map, to realize a related specification over y[1]. This is a section of the operation extracting spans, not an equivalence of the universe of shifted codes with spans. □

## 4. The higher signature and its representation theorem

Let G classify small spans of families. Explicitly at y[k] use dependent presheaf families with fibres sets in the chosen small universe at each generalized element, restrictions under substitutions, and two natural maps. Code reindexing is composition, and decoding is evaluation at the identity. A span over Δ gives a classifying map Δ→G by restricting to every generalized element; its decoding is naturally isomorphic to the original span. With the split family convention this is stable under reindexing. G itself need not be κ-small.

Write E_0→A_i (i=0,1) for the universal two projections over G. Let O over G classify pairs of their sections: dependent products over A_i of the corresponding projection fibres, followed by their product. The ordinary fields trr/liftr and trl/liftl are exactly these two section choices.

Define K=P G×_{G×G}(E_0×E_0) with projection h:K→P G. The relative span over K has apex the fibre of P E_0 over the full shifted base and the two prescribed endpoint witnesses. Its side objects are the analogous fibres of P A_i over the shifted base and the projected endpoint witnesses. All fibre conditions include the same P G coordinate; omitting this condition would change the dependent signature. The relative span is classified by r:K→G. Let P_G:E/G→E/P G be dimension shift on the slice. Since it preserves colimits, it has a right adjoint Q_G; explicitly at g:y[k]→G, the fibre Q_G(Z)(g) consists of maps P y[k]→Z over P G. Restriction precomposes with shifted representable substitutions. Yoneda and density give the adjunction.

Define

$$
F(X)=O\times_G Q_G\Pi_h r^*X .
$$

For a code context Δ→G put K_Δ=PΔ×_{P G}K, with base r. The adjunction and pullback universal property give

$$
\operatorname{Hom}_G(\Delta,F(X))\cong
\operatorname{Hom}_G(\Delta,O)\times\operatorname{Hom}_G(K_\Delta,X).
$$

The last Hom uses the *relative* classifier r. This is the shifted-input field .id.p, which acts on arbitrary complete endpoint triples, not a field with unshifted self input. The displayed construction is positive. Pullback, dependent product and Q_G preserve limits; product with fixed O preserves connected limits. Thus F preserves the limit of its terminal ω-sequence H_0=1_G, H_{j+1}=F(H_j). Its limit H is final: the shifted sequence has the same limit, yielding H≅F(H), and finite unfoldings of a coalgebra form its unique cone and unique coalgebra morphism. The fibres remain small since the formula at a generalized code quantifies only over a small shifted representable and small endpoint fibres.

The first component of the structure map interprets ordinary projections. The second, by adjunction, is K_H→H over r and interprets the higher projection. Inverse structure assembles these data with projection equations. A state object S with S→O and K_S→S has an F-coalgebra and hence a unique morphism into H, satisfying its equations. This interprets positive state-coalgebra corecursion. For a projection at a distinguished axis j of a higher cube, move j first and use this same operation, keeping other axes as parameters. Permutations transport the chosen axis and parameter substitutions commute with the operation. This is not an assertion that all higher comatches in the implementation are justified; extensional η in the model does not assert judgmental η in native Narya.

**Theorem 4.1 (representation).** For a span over Δ classified by γ, terms Δ→H over G are naturally in bijection with pairs of ordered matching structures on its projections p_i:E_Δ→A_{i,Δ}.

Proof. Let Δ_0=Δ and Δ_{n+1}=K_{Δ_n}. Use the convention that the first relative formation fixes the first marked axis, the next formation fixes the second, and so on. Since P acts by precomposition, PΔ_n(m)=Δ_n(1+m) inserts the new axis after the existing n marks in the original underlying cube. The inductive identifications are

$$
\Delta_n\cong P^n\Delta\times_{M_n\Delta}M_n E_\Delta,
$$

with the apex P^n E_Δ over this object by its full base and boundary, and side object M_n E_Δ×_{M_n A_{i,Δ}}P^n A_{i,Δ}. At n=0 these are the original context and span. At n+1 the shifted old context retains the first n faces varying in the new axis. Two endpoint witnesses in the relative span supply the new opposite faces. Their matching conditions are precisely agreement on intersections with all the old faces. This identifies the full new boundary and the projected boundary conditions, naturally in unmarked parameters. The relative projection is therefore d_n(p_i). Applying the Hom adjunction j times identifies Hom_G(Δ,H_j) with the section pairs at depths 0≤n<j. The truncations forget the last pair. Representable Hom preserves the terminal-sequence limit, giving the claimed bijection, natural under maps of coded contexts. □

No equations identifying different orders of iteration have been added. The theorem interprets the specific five-field signature and positive state-coalgebra rule, not a full syntax with arbitrary partially specified higher comatches.

## 5. Ordered matching is weaker than mono lifting

**Proposition 5.1.** There is a presheaf X for which X→1 has an ordered matching structure but does not lift against every monomorphism.

Proof. Specify the truncated presheaf through dimension two. There is one vertex and two edges d,e, with d the degenerate edge. A square boundary is four edges. When both edges parallel to some axis are d and the transverse edges agree, take the unique corresponding degenerate square; if both axes qualify the square is twice-degenerate. Otherwise take two squares ordered by the two total orders of their axes. Faces return the indicated edges, degeneracies give the degenerate squares, and transposition exchanges the orders while permuting boundary data. These define restrictions on all truncated substitutions: factor through constants, distinct retained variables and permutations. Composing these restrictions amounts to the same face or degeneracy, or, when two variables survive, transport of the square order. Take the right Kan extension from the full truncated subcategory (2-coskeleton). Higher cells are then compatible low-dimensional face assignments, including their degeneracies and permutations.

For n=0 choose the wholly degenerate cube. For n=1 the prescribed faces supply all low faces except marked edges and mixed squares; fill missing marked edges by d and mixed squares by the forced degeneracy or the marked-first order. For n=2 only squares varying both marked axes are missing; fill them by the forced degeneracy or the ordered marked axes. For n≥3 every low face lies on the marked boundary and compatibility gives a unique assignment. These choices are natural in the parameters: faces and permutations reindex the low faces; if a mixed square degenerates in its parameter axis, its marked edges are d and its other edges degenerate, giving the forced degeneracy. No marked variables are deleted by parameter substitutions. All remaining supplied faces restrict by their own naturality. The coskeleton extends this compatibility to all cubes.

The boundary consisting of e on all four sides is invariant under the swap τ. Its two fillers are exchanged and neither is fixed. Therefore the mono ∂y[2]/⟨τ⟩→y[2]/⟨τ⟩, with its given boundary map to X, has no extension: by Yoneda and the quotient universal property an extension is precisely a fixed square with that boundary. □

For completeness, in classical semicartesian presheaves all-mono lifting is equivalent to lifting against quotient boundaries ∂y[n]/J→y[n]/J for all subgroups J≤Σ_n. To prove sufficiency, a cube is degenerate in axis j iff it is fixed by setting j to 0. Those endomorphisms commute, so remove every inessential axis at once to get a unique nondegenerate support and representative up to permutation. Adjoin nondegenerate orbits outside a subpresheaf in increasing dimension. Each orbit is attached by its quotient boundary, where the quotient group is its stabilizer: proper faces are already present, and unique nondegenerate support shows no distinct orbit interiors are identified. Taking unions gives the original inclusion. Choose representatives and extensions externally, and lift across the stages; the same proof works over a base with its fixed characteristic maps. Necessity is immediate. This observation is not needed for the main theorem.

## 6. Indexed specifications and the positive theorem

Use an indexed polynomial specification (I_i,A_i,B_i,k_i) on each side i=0,1; in internal notation its endofunctor over I_i is Σ_{a:A_i(i)} Π_{b:B_i(i,a)} X(k_i(i,a,b)). Related indices U project by q_i to I_i. The complete label object A_E over U has triples (a_0,a_1,α), where α is a label witness. The complete branch object B_E over A_E has triples (b_0,b_1,ρ). The related transition k_E:B_E→U projects to the corresponding side transitions and retains the related-index witness. This is precisely the dependent data in corr_𝕄_spec. Denote the label projections by ℓ_i:A_E→q_i^*A_i, and the branch projections by π_i:B_E→ℓ_i^*q_i^*B_i, where B_i is regarded as a family over the side total label object. All branch hypotheses are over the entire complete label object.

Let M_i and M_E be the final coalgebras. Indexed polynomials preserve inverse ω-chain limits: dependent product and pullback preserve limits, and dependent sum over a fixed label map preserves connected limits (the label is shared by a compatible cone). Their terminal sequences therefore give final coalgebras by the cone argument in §4.

**Theorem 6.1 (ordered preservation).** If π_i is an isomorphism and ℓ_i has an ordered matching structure, there is a tree projection T_i:M_E→q_i^*M_i with an ordered matching structure. This construction is natural in external context reindexing. If both sides satisfy the hypotheses, the complete comparison span has an interpreted higher bisimulation.

Proof. Put X_r=P_E^r1_U and Y_r=q_i^*(P_i^r1_{I_i}), using P_E,P_i for the polynomials (not dimension shift). The branch isomorphism supplies a unique complete branch above each side-i branch, defining compatible projection maps p_r:X_r→Y_r by induction. At r+1 project the label and reindex its child family by that inverse projection; the transition equation ensures the child index is correct. Passing to the limit yields T_i, with its corresponding root and child equations.

Let m_r:X_{r+1}→X_r×_{Y_r}Y_{r+1} be relative truncation. For each marked dimension n construct chosen lifts of m_r against every marked pullback D_∂→D, natural in maps of problems. At r=0, m_0=ℓ_i, so use Lemma 3.1. At r≥1 a problem supplies x:X_r and y:Y_{r+1} over D with equal projected depth r, and z:X_{r+1} over D_∂ compatible with both. The full related root label is already fixed by x. Let B_D→D be the dependent domain of its complete branches, marked by the composite B_D→D→y[n]. Its marked boundary is B_D×_D D_∂. Reindex its base to U by the combined successor transition. The related depth-(r−1) child from x and projected depth-r child from y are compatible by the given truncation equation; z supplies the prescribed depth-r related child on the marked boundary. Apply the preceding lift of m_{r−1} to this problem over B_D. The resulting family of depth-r children and fixed label give the desired depth-(r+1) related tree. It extends z and truncates to x. Every projected child is accounted for because π_i is invertible. Pullback of child domains and naturality of the previous operation prove naturality of this lift.

For the full lift start at depth zero and use these specified operations recursively with the truncations of the prescribed full y and partial z. The compatible sequence gives a map to the limit M_E, with the required equations at every depth; naturality holds by uniqueness of maps to the limit. No additional countable choice of fillers is needed. Taking D=y[n+m] and varying m gives sections of d_n(T_i).

When both projections are invertible, regard M_E over Z=Σ_{u:U} M_0(q_0u)×M_1(q_1u) using (T_0,T_1). Its fibre over (u,x_0,x_1) has a comparison coalgebra: the label gives the related label witness; each complete branch leads to the child over the prescribed side children, because the projections use the unique inverse branches. Conversely any coalgebra for the ordinary comparison polynomial over Z forgets to a combined coalgebra over U. Its two prescribed tree maps satisfy the projected coalgebra equations. The unique map to M_E commutes with those maps by side finality (regard each total state object over I_i via q_i). It is consequently a comparison coalgebra map over Z and is unique by combined finality. This proves that the fibre of (T_0,T_1) is final for the comparison polynomial. Theorem 4.1 then packages the ordered sections of the two projections as the interpreted higher structure on that comparison span. All operations commute with pullback of external contexts by the pullback laws for polynomial families and the natural marked extension construction. □

The strength of the branch premise is intentional. It is not necessary for every individual lift, and no claim is made that it follows from raw higher bisimulation. In extensional semantics it says that both *complete* witness fibres are singleton families. A uniform contraction of complete pairs in a parametric interpretation has coherent higher action, so relative full-pair contraction follows by the already checked [contr_pair_bridge](../fibrancy/foundations/contraction.ny) lemma in its ambient rules; mere separate endpoint contractions do not supply that action. This latter observation is not a native proof of Theorem 6.1.

Theorem 6.1 does not need a choice of permutation-invariant fillers. For a strict comparison to the stronger all-mono result, use X from Proposition 5.1 as source labels, terminal target labels, diagonal common singleton branches and constant terminal label relation. The combined M-type is X^N (countable stream product), and both ordered structures exist by the theorem. X is a retract of this product by constant stream and head evaluation. All-mono lifting is closed under retracts, so the stream object cannot have it. Thus the weaker hypothesis is useful even with unbounded tree depth.

## 7. Relative code of an ordinary M-type

Consider an actual shifted specification of a small ordinary indexed polynomial and prescribed endpoint trees. The dependent-function decomposition in [Altenkirch–Chamoun–Kaposi–Shulman, Problem 3.7(6)](https://doi.org/10.1145/3632920) describes a shifted child function by its two endpoint functions and a natural apex action on each relative input, with the corresponding endpoint equations. Reconstruction on a generalized input uses its marked constant or its unique marked variable, moving that variable first. The two cases are compatible with substitution by the given endpoint equations; reconstruction and evaluation are inverse. This is the same case analysis as Lemma 3.1, not preservation of arbitrary dependent products by P.

At finite observation depth r, take the fibre of the shifted finite tree over both prescribed depth-r endpoint trees and the related index. It is naturally isomorphic to the depth-r approximation of the upstream relative-code polynomial with full endpoint trees in its indices. At r=0 both sides are terminal. At r+1 the shifted label with fixed endpoints is exactly the relative root label. After choosing it, the relative dependent child function is, by the preceding decomposition, a family of relative children over all complete branch triples, over the prescribed endpoint child trees and the related successor index. Induction identifies each depth-r child fibre with the corresponding code approximation. These maps preserve observations and commute with truncations, and parameter substitutions. P and fibre pullbacks preserve inverse limits, so we obtain

$$
\operatorname{Br}_{M}(x_0,x_1)\cong
M(\mathsf{M\_code\_spec})(x_0,x_1)
$$

with full related specifications and indices understood. This also applies to an ordinary comparison polynomial. No invertible-branch assumption is needed in this actual-relative-code theorem; it is distinct from the construction of projections of a combined tree. It asserts an isomorphism in the extensional model, not native conversion or identification of all possible shifted universe codes.

The upstream axioms 𝕄_ext and refl_𝕄_ext hold in this interpretation. A diagonal-equality comparison yields equality of root labels and recursively of children at equal branch arguments; induction gives equality of every finite unfolding, hence equality in the limit. For the relative type apply the relative-code isomorphism and the same argument to its relative branch domain and fixed endpoints. This validates the extensionality principles semantically. It does not eliminate the axioms from native intensional proofs.

## 8. Unrestricted higher lifting fails in this interpretation

Define K(n)=Bool^(Hom_C(0,n)), with restriction by precomposition on vertices. The two constant global points are distinct at 0. Since each vertex of a cube with a positive number of marked axes lies on some marked face, a compatible marked boundary determines the full Boolean vertex assignment uniquely. For n=0 choose the constant false assignment. These give natural ordered sections of K→1; id_K has identity sections. Theorem 4.1 therefore supplies the interpreted higher bisimulation of the collapse span K←K→1.

Take terminal indices and transitions, both label objects K with diagonal equality, and branch objects K and 1 with this collapse span. The label span and index span also have interpreted higher bisimulations (identity projections). The original unrestricted hypotheses are satisfied in this interpretation. But Proposition 2.1 rules out even forward lifting: the exposing source tree has child labels k_0,k_1 at the two constant branches, and the unique target child would have to preserve both. The two points are distinct under diagonal equality. This uses actual internal exponentials and lists in the presheaf category, not pointwise function sets with unspecified restrictions.

The original proposal takes an arbitrary specification correspondence. If actual shifted specifications are additionally desired, Lemma 3.2 realizes this same example over y[1] using its total index, label and branch spans and transition maps. Taking the marked identity cube gives the desired endpoints and relative data. Thus nonrealizability of the input span is not the reason for failure.

**Corollary.** Within the specified signature interpretation, unrestricted higher bisimulation of the component correspondences does not imply the ordinary indexed M-type comparison admits higher bisimulation; strengthening the complete branch projections to isomorphisms suffices by Theorem 6.1. The two statements use a common semantics. Neither is a theorem about all additional rules of the native checker.

## 9. Relation to existing work and remaining obligations

The dependent-function reconstruction and semicartesian setting are from Altenkirch, Chamoun, Kaposi and Shulman, *Internal Parametricity, without an Interval*, POPL 2024, DOI 10.1145/3632920, especially Problems 3.5 and 3.7. Shulman's higher-codata design and unfinished indexed comparison are recorded in the source pinned above and the [Narya documentation](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/higher-types.rst). Van den Berg and de Marchi's work on [non-well-founded trees](https://arxiv.org/abs/math/0409158) and [indexed final coalgebras](https://arxiv.org/abs/math/0508531) supplies categorical context. For this paper's restricted polynomials the required finality is proved directly. Tanaka, *Effective Kan Fibrations for W-Types in Homotopy Type Theory*, TYPES 2024 proceedings (2025), [Theorem 38](https://doi.org/10.4230/LIPIcs.TYPES.2024.8), proves effective Kan structure of M-types under its hypotheses in simplicial sets. Its terminal-sequence method is closely related; the interface here is ordered full-boundary sections on comparative indexed projections. Awodey, Cavallo, Coquand, Riehl and Sattler, *The Equivariant Model Structure on Cartesian Cubical Sets* (2026), [DOI](https://doi.org/10.1016/j.aim.2026.110965), addresses a distinct equivariant filling problem in Cartesian cubes. Proposition 5.1 does not refute their results or assert a model structure for BCH cubes.

The present mathematical claims are written proofs; the elementary factorization argument and standard finality constructions are not novelty claims. The originality of the combined preservation/representation result needs a targeted related-work review. No claim of soundness for arbitrary native higher comatches, intensional conversion, productivity, modalities, or a univalent universe is made. Nor is native syntactic nonderivability established: additional unmodelled rules could change what is provable. This is a candidate standalone mathematical note and does not resume the computational-univalence programme.

See [manuscript audit](MANUSCRIPT-AUDIT.md) for source checks, finite executable evidence, and outstanding independent verification; see [obstruction README](README.md) for the historical proofs and exact source provenance.
