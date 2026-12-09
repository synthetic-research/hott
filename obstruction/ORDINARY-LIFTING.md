# Forward lifting without higher corecursion

9 December 2026. Mathematical proof development requested by the owner after the documentary reassessment. Scope: the ordinary tree and indexed forward-lifting problem underlying the existing obstruction. This is one bounded task, not a resumption of the native universe investigation. No numbered checkpoint, new Narya code, or independent kernel validation.

**Hypothesis and stopping criterion.** Isolate a proof of the elementary obstruction that does not depend on Narya's unchecked corecursion, and determine a sufficient ordinary indexed lifting condition using the complete branch-witness fibre. Stop with a precise theorem and proof or a counterexample to that condition. Relevance: this tests whether the negative result constrains the higher comparison interface rather than coinductive computation in general.

**Prior work.** [Technical note](TECHNICAL-NOTE.md), [current source](tests/selected_branch_criterion.ny), [source audit](../formalisation/INDEXED-M-TYPES.md), [upstream bisim.ny 716–836](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L716-L836) and [pinned Narya codata documentation](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/codata-types.rst) reread. The upstream trr construction selects a backward branch and witness; its unfinished liftr must instead accept every related branch triple. [Relational lifting comparison](../literature/relation-lifting-comparison.md) explains why the universal function clause is not ordinary covariant Barr lifting. For context, van den Berg and de Marchi, [Non-well-founded trees in categories](https://arxiv.org/abs/math/0409158) and [Models of non-well-founded sets via an indexed final coalgebra theorem](https://arxiv.org/abs/math/0508531), study categorical existence of M-types; their abstracts were consulted, not their full proofs. The present statements use only the explicitly stated final coalgebra assumptions, not an asserted theorem of those papers.

## 1. Exact finite-word criterion (ordinary intensional mathematics)

Fix types B,C and R:B→C→U in a stratified ordinary dependent theory with Π, Σ, identity, and lists. Write E=Σ(b:B).Σ(c:C).R(b,c), p:E→B and q:E→C. A full constant-branching labelled tree is a function List(D)→A. Define
```
T(A,D) = List(D) → A
recv(x) = x([])
send(x,d)(w) = x(d::w)
Compare(x,y) = Π(w:List E). Id_B(x(map p w), y(map q w))
Lift(R) = Π(x:T(B,B)). Σ(y:T(B,C)). Compare(x,y)
Factor(R) = Σ(s:C→B). Π(b:B)(c:C). R(b,c) → Id_B(s(c),b)
```
The orientation of the equality here is opposite to the label field in tree_collision.ny; inversion switches them. This finite-word comparison quantifies over the relation witnesses themselves, not merely the support of R.

**Theorem 1.** Given b0:B, there are maps Lift(R)→Factor(R) and Factor(R)→Lift(R). The latter does not require b0. No function extensionality, UIP, truncation, choice, univalence, or corecursion is used in these maps.

*Proof, necessity.* Define expose([])=b0 and expose(b::w)=b. Apply lift to expose, obtaining y and h. Set s(c)=y([c]). For each r:R(b,c), h([(b,c,r)]) has type Id_B(b,s(c)); invert it. This yields Factor(R).

*Proof, sufficiency.* Given (s,h), set y(w)=x(map s w). For v:List E construct
```
P(v) : Id_List(B)(map p v, map s (map q v)).
P([]) = refl
P(e::v) = ap2(cons, inverse(h(p e,q e,witness e)), P(v)).
```
Here ap2 is ordinary two-argument congruence, derived by two identity eliminations. Applying x to P(v) gives the required Compare(x,y). This is induction on a finite word; there is no recursive call on a coinductive witness. □

**Empty-carrier qualification.** Without b0 one still has maps Lift(R)↔(B→Factor(R)): extract a factorization for each b0; conversely use x([]) to obtain a factorization before lifting x. For B=Empty and C=Unit, Lift(R) is vacuous and Factor(R) is empty. Thus dropping the inhabitance premise from Theorem 1 would be wrong.

**Corollary.** Given s0:C→B and λ(c):R(s0(c),c), Lift(R) and Unique(R)=Πb b' c. R(b,c)→R(b',c)→Id_B(b,b') are mutually derivable, without assuming B inhabited. Necessity for arbitrary b,b',c,r,r' uses expose with root b and compares its two relevant singleton observations. Sufficiency defines h(b,c,r)=Unique(s0(c),b,c,λ(c),r) and invokes Theorem 1's second map. No uniqueness of elements of R(b,c) is required. The maps are not asserted inverse, nor are the witness types asserted equivalent.

### 1.1 Connection to the actual coinductive interface

In Set, or internally in a presheaf topos with its extensional equality, List D is the coproduct of finite powers D^n. The exponential A^(List D) is final for F(X)=A×X^D. For any coalgebra H with observations a:H→A and t:H×D→H, define its unique map h:H→A^(List D) by evaluating a after traversing the finite word using t. The coalgebra equations follow by the empty word and cons cases; induction on words proves pointwise uniqueness, and exponential extensionality gives equality of morphisms. This proves finality and does not appeal to a compiler's productivity checker.

The comparison family indexed by (x,y) is final for the corresponding indexed comparison polynomial: the label is the equality at [], and its child at e is the family of equalities at words e::w. For any comparison coalgebra, follow its child transitions for a given word v and read the terminal label. This constructs the unique comparison morphism, by induction and the fact that extensional equality witnesses are subsingletons. Thus the finite-word criterion is a theorem about the actual ordinary final coalgebras in this semantics, not merely a finite truncation of comparison. In ordinary intensional MLTT we claim only the explicit function/list constructions and finite observation maps; no unproved uniqueness of maps or equality of Narya codata is needed.

## 2. A sufficient condition for ordinary dependent indexed forward lifting

Use the exact notation of indexed.ny/upstream bisim.ny: specifications (I_i,A_i,B_i,k_i) for i=0,1, with index correspondence Q(i,j), label correspondence L(i,j,u,a0,a1), branch correspondence R(i,j,u,a0,a1,α,b,c), and related transition k2. Assume the indexed final coalgebras M_i and M_corr exist for these polynomials in a locally cartesian closed category with extensional internal equality. We give a morphism of ordinary indexed families, not a proof of existence of those final coalgebras in arbitrary categories. Set and the concrete presheaf setting are intended semantics; no model theorem for all Narya rules follows.

Assume a chosen forward label lift: for each (i,j,u:Q(i,j),a0:A0(i)), choose a1:A1(j) and α:L(i,j,u,a0,a1). For every such selected pair and c:B1(j,a1), assume a chosen centre
```
v_c=(b_c,r_c) : V_c = Σ(b:B0(i,a0)). R(i,j,u,a0,a1,α,b,c)
```
and contraction h_c(v):v_c=v for EVERY v:V_c. These are outer equalities of complete pairs. They imply that the right projection of the branch-witness span has singleton fibres in this extensional setting. No condition on arbitrary unselected label pairs is needed for this theorem. No higher bisimulation of component correspondences is assumed.

**Theorem 2.** There is ordinary indexed forward lifting: for every (i,j,u,x:M0(i)) a target y:M1(j) and a comparison z:M_corr(i,j,u,x,y). The target is the unfolding of the upstream selected-branch algorithm. In particular this is a sufficient strengthening of the ordinary lifting hypotheses, not a necessary condition for all possible liftings or a proof of the higher isBisim conclusion.

*Proof.* Define the state family over target indices j by
```
S(j) = Σ(i:I0). Σ(u:Q(i,j)). M0(i).
```
For a state s=(i,u,x), put a0=recv x and choose (a1,α) by label lifting. Give S a target-specification coalgebra: its label is a1, and its c-child in S(j') is
```
j' = k1(j,a1,c)
s_c = (k0(i,a0,b_c),
       k2(i,j,u,a0,a1,α,b_c,c,r_c),
       send(x,b_c)).
```
Finality of M1 supplies the coalgebra morphism T:S→M1. In the extensional internal language its equations are recv(T(s))=a1 and send(T(s),c)=T(s_c). Use these equations to identify the dependent types below (no judgmental computation in intensional Narya is claimed).

The comparison index object Z consists of tuples (i,j,u,x,y) as in corr_M_spec. Define the graph index map ι from the total state object Σ(j).S(j) to Z by ι(j,i,u,x)=(i,j,u,x,T(s)). Let W(z) be the fibre of ι over z; internally W(z)=Σ(s_total).(ι(s_total)=z). We construct a comparison-specification coalgebra on W.

At the graph index ι(s), its label is α. For an arbitrary comparison branch (b,c,r), the required successor index is
```
F_c(b,r) =
  (k0(i,a0,b), j',
   k2(i,j,u,a0,a1,α,b,c,r),
   send(x,b), send(T(s),c)).
```
This is a well-typed map V_c→Z: the target index j' and target child are fixed throughout this map, while the source index, related-index witness and source child may all vary dependently. By the coalgebra equation of T,
```
F_c(v_c) = ι(j',s_c).
```
Apply F_c to h_c(b,r). Composition with this displayed equality gives ι(j',s_c)=F_c(b,r). Hence (j',s_c), with that equality, is an element of W(F_c(b,r)). It is the required comparison child. For arbitrary z and (s_total,p):W(z), transport the preceding label and child data along p; in extensional equality this is simply the same indexed fibre. This defines a coalgebra on W with exactly the total branch triple domain of corr_M_spec, not just its selected branches.

By finality of M_corr there is a morphism W→M_corr. At z=ι(s), apply it to (s_total,refl). Its value is a comparison between x and T(s), completing the proof. □

### 2.1 Scope and why the full pair matters

This proof uses finality twice. It replaces unchecked nested corecursion with ordinary coalgebra morphisms under explicit existence assumptions. The construction of the W-coalgebra does not inspect a recursively constructed comparison. In an intensional implementation the dependent transports and coherence of the unfolding equations must be supplied; the categorical proof does not certify that implementation.

The index k2 depends on r. A path b_c=b between source branches alone does not identify k2(...,b_c,c,r_c) and k2(...,b,c,r). The path of pairs in V_c is exactly what lets F_c act on both data. Contrast Section 1: k2 is constant there and the label observations do not depend on the relation witness, so mere source-partner uniqueness suffices. We make no claim that contraction of V_c is necessary, or that arbitrary noncontractible V_c preclude all possible dependent lifts.

One can apply the theorem with source and target exchanged if the corresponding label lift and opposite full branch fibres are supplied. This gives ordinary maps both ways with comparison witnesses, not the recursive higher field of raw isBisim. In particular the theorem supplies no higher parametricity or computational universe theorem.

## 2.2 Endpoint uniqueness does not suffice in general

Here is a counterexample in ordinary Set to replacing the complete-pair contraction by uniqueness of source branches, even when both branch types are singletons and all label correspondences are bijections.

Both index types are Unit, both label types are Bool, both branch types are Unit, and both index transitions are constant. Let the index correspondence Q(*,*) be Bool. At index witness u, the label correspondence L(u,a0,a1) is the equality a1=a0 xor u. It has chosen inverse maps (xor with u is an involution), and its fibres are subsingletons. At every related label pair, set R(*,*)=Bool, independent of all labels and index witnesses, with the chosen relation witness false in either direction. Both endpoint-partner uniqueness conditions hold because both branch types are Unit. However, the complete backward branch-witness fibre is Unit×Bool, not contractible. Set the related-index transition k2(...,r)=r.

Take initial index witness u=false and the source tree constantly labelled false. Suppose a target y and a comparison exist. Its root label witness requires recv(y)=false. The comparison has two children, one at each branch triple (*,*,r) for r=false,true. Both children compare the SAME source child and SAME target child, because neither ordinary tree branches on r. Their next index witnesses are false and true respectively. The label witnesses at these two children require

    recv(send(y,*)) = false xor false = false,
    recv(send(y,*)) = false xor true  = true.

Contradiction. No target works, not just the selected unfolding.

Thus uniqueness of both endpoint partners, even together with bijective label correspondences, inhabited relation fibres and chosen witnesses in both directions, is insufficient for general dependent indexed forward lifting. The relation witness can carry essential information in the transition. This is an ordinary Set counterexample to that weakened sufficient condition; the ordinary two-way chosen witnesses here are NOT a claim that the Bool-valued witness family has a raw higher isBisim in a specified parametric interpretation. The counterexample is distinct from the earlier strict-label endpoint collision and makes no assertion that full branch-fibre contraction is necessary.

## 3. Outcome and verification

The finite-word proof strengthens the existing theorem and is expressible using ordinary inductive lists, avoiding coinductive productivity assumptions. The indexed theorem supplies a sufficient condition in an explicitly stated ordinary categorical setting, identifies why the selected-branch recursion alone is inadequate, and does not establish that this condition holds for the specialised HOTT fibrancy construction. The elementary relational and finality arguments are not claimed novel. New proofs are written mathematics; not yet mechanically checked. No new native files, tests or manifest entries, no claims about the soundness of the full experimental calculus. The next question of interpreting raw higher bisimulation is treated separately in [PRESHEAF-COUNTEREXAMPLE.md](PRESHEAF-COUNTEREXAMPLE.md). No resumption of native universe research.

## Higher follow-up

[Higher lifting](HIGHER-LIFTING.md) proves a semantic strengthening with complete branch fibres contractible over all related labels and label projections lifting against monos. Both combined tree projections then lift entire prescribed cubical boundaries (assuming the hypotheses for both). A finality argument identifies their joint fibre with the ordinary comparison M-type. No native higher isBisim claim.
