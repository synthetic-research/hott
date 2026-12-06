# XXXIX-A — Independent object calculus: inner identity at the set/groupoid level

Continues PR #8, after XXXVIII-N. This is the independent-calculus
track, not an extension of native Narya or a claim to have solved
its comparison realization. The first goal is to separate
semicartesian marked observation from homotopical identity in an
explicit stratified semantic fragment. The groupoid identity
construction is classical (Hofmann–Streicher); its use here is a
calibration and a diagnosis of the next obstruction, not a new
model of full HoTT.

## 1. Two distinct directions of structure

Keep C, the semicartesian cube category, as the external
observation/restriction index. Use strict functors
Gamma:C^op -> Gpd as contexts, rather than merely Set-valued
presheaves. For each n, Gamma(n) has objects and invertible
arrows. The arrows are the candidate INNER identity data;
they need not be equalities of objects or marked axes of C.
Outer equality in this metatheory remains literal equality of
chosen data. No equality reflection or identification of
outer and inner identity is asserted.

The total category E_Gamma has objects (n,gamma). An arrow
(m,delta)->(n,gamma) is a cube substitution alpha:m->n
and a vertical isomorphism delta->Gamma(alpha)(gamma).
Composition is by the cube composition and restricted
vertical isomorphisms. A split dependent type A over Gamma
is a strict contravariant functor E_Gamma^op -> Gpd, with
small fibre groupoids at a specified universe level. Its
context extension is the fibrewise Grothendieck construction:
objects (gamma,a); a morphism over an arrow f of E_Gamma
is an isomorphism a' -> A(f)(a) in the source fibre.
Cube reindexing uses the arrow with identity vertical part.
Context substitution is precomposition on these categories
of elements; a term is a coherent section. For a set-valued
fibre the isomorphism condition is just equality. A dependent
sum is given by the same Grothendieck construction over
the fibre of its first summand; reindexing is functorial.
For set-valued A and B over Gamma.A, the dependent product
at (n,gamma) is the set of compatible sections of B over all
generalized A inputs above (n,gamma): for each arrow f to
(n,gamma) and a in A(dom f), choose a B-value at (dom f,a),
commuting with further restrictions. Reindex by composing
arrows. Evaluation uses the identity arrow, abstraction
restricts its term to each input, and these operations
satisfy beta and eta as maps of the chosen data.
This is the set-fibre product construction, not yet an
elaboration and normalization theorem for full dependent
groupoid-valued products or general inductive types.

## 2. Inner identity and the J calculation

For a groupoid-valued A, the identity type at (gamma,a,b)
is the DISCRETE groupoid on Hom_{A(gamma)}(a,b).
Its restriction on a base change f and endpoint arrows
u:a'->A(f)a, v:b'->A(f)b sends p to v^{-1} A(f)(p) u.
Identity and composition follow by functoriality and
cancellation. The reflexive section uses identity arrows.

Let T be the total context of triples (a,b,p:a->b) over
Gamma. There is a functor r:T->Gamma.A forgetting b,p,
and i:Gamma.A->T inserting (a,a,id_a), with r i=id.
There is a canonical NATURAL vertical isomorphism
k:i r -> id_T with components (id_a,p) at (a,b,p).
For an arrow between triples, naturality is precisely
the commuting endpoint square (including the base
restriction). At a reflexive triple k is literally identity.

For any strict dependent motive P:T^op->Gpd (using
the total category of generalized contexts), and branch
d over i, define J at t by P(k_t^{-1})(d(r t)).
This is transport from the reflexive triple to t.
For a section with nontrivial coherence arrows, take
the image of those arrows using P and the naturality
square of k; the coherence equations follow from
functoriality. At i(a), k is identity and r i=id, so
J reduces to d(a) in the split presentation, including
its section action along the reflexive context. Pullback
of the construction along a context map commutes with
the formula, since r,i,k are defined fibrewise using
identity, p and composition. This proves the semantic
identity eliminator and beta calculation for the indicated
strict action fragment, including nonconstant cube contexts.
It does not derive J from marked filling or give a
decidable conversion algorithm on arbitrary syntax.

## 3. A stratified universe of SET-valued families

Use the same inaccessible size levels as XXXVII-N. Replace
the discrete universe of actual presheaf codes by a strict
groupoid-valued presheaf V_i:
  objects V_i(n) = Fun((C/n)^op, Set_i),
  arrows = natural isomorphisms of these functors.
Restriction along alpha is precomposition for both objects
and arrows. Do not quotient objects by isomorphism.

Decode at (n,A) by A(id_n) as a discrete groupoid.
A generalized arrow with cube substitution alpha and
vertical isomorphism g:A'->alpha^* A acts contravariantly:
restrict A along alpha, then apply g^{-1} at id.
This is functorial by naturality of g and the composition
in E_V. A set-valued type F over a groupoid context is
classified by the functor gamma |-> code
(alpha:m->n |-> F(m,Gamma(alpha)gamma)), with restrictions
given by F. A vertical arrow gamma->gamma' induces
the natural isomorphism by inverse reindexing along its
restricted vertical arrows. Naturality follows from
the commuting squares of the total category. This gives
strict chosen classification under cube substitution and
the prescribed vertical actions. It classifies SET-valued
fibres, not arbitrary groupoid-valued fibres.

At (n,A,B), inner Id_V(A,B) is the discrete groupoid of
natural isomorphisms A->B. The equivalences of the decoded
set families over y_n are exactly natural bijections:
a natural map with contractible set fibres at every
generalized input is bijective componentwise, and its
inverse is natural by cancellation; conversely each
natural bijection gives those contractions. Under the
chosen split singleton witness presentation, the
equivalence data are uniquely determined by the natural
bijection (or canonically isomorphic to it for a different
proof presentation). Thus idtoequiv acts by the underlying
natural bijection, because J transport in El is the
vertical action of that very isomorphism. Its inverse sends
a natural bijection to the corresponding path. Reindexing
commutes with both maps. This is a semantic univalence
calibration for the set-classifying universe, not a
syntactic univalence computation theorem.

V_i is groupoid-valued and large at level i. Even after
moving to a larger size level it is NOT a set-valued fibre:
the two-element set code has a nontrivial permutation
loop. The classifier above cannot classify V_i itself.
A hierarchy of these set classifiers is therefore NOT
a cumulative hierarchy of univalent universes of all
the types of the theory. This is a truncation obstacle,
separate from size and Type:Type.

## 4. Exact next obstruction: higher identity of equivalences

In the groupoid construction every identity fibre is
discrete. Consider the groupoid B C2 with one object and
automorphism group the cyclic group of order two. The
identity equivalence of B C2 has natural automorphisms
given by the centre of C2, which has two elements.
Thus its groupoid of self-equivalences and natural
isomorphisms is not equivalent to a discrete groupoid.
A groupoid-valued classifier with discrete identity
fibres cannot have an identity-to-equivalence equivalence
for this type when equivalences retain their natural
isomorphisms. Merely adding more size levels or quotienting
equivalences by natural isomorphism discards these loops.
It does not repair higher univalence.

The next step is to replace the vertical groupoid action
by a genuinely higher action (at least a 2-groupoid
calibration), with identity elimination, transport of
dependent motives and higher coherence. The independent
observation index C may still be used for restrictions.
The old Set-valued marked finality theorem does not
automatically extend: contractible groupoid fibres need
not be literally terminal; homotopy-coherent limits and
the relevant homotopy pullbacks must be justified. In
particular no inference of native ComparisonDiagonalLifts
is made. Nor does adding an inner identity direction
automatically supply a model of guarded observation
objects in the enriched setting.

## 5. Executable calibration

inner_identity.py implements a strict sublanguage of
V_i: a code at dimension n is a finite set at each vertex,
decoded at a generalized map by the product over its
residual vertices. A path is a bijection at each vertex.
These code families have natural restriction and inverse
by construction; arbitrary presheaf codes are NOT
implemented. At dimension one the two endpoint cardinalities
are 2 and 3, so there are 12 bijections between differently
named codes and 12 loops of one code. Some loops act
nontrivially on elements. Composition and inversion act
pointwise. The graph motive at (A,B,p) consists of pairs
(a,b) with b=p(a); its diagonal branch is (a,a), and
J computes (a,p(a)). For endpoint isomorphisms u,v the
path becomes v p u^{-1}; the test checks the full square
and transport of both components of the graph.

Local execution of the exact script gave:
  12 paths between distinct codes; 12 loops
  864 transport composition; 648 cube restrictions
  72 J beta; 10368 J square naturality
  C2 identity equivalence has two natural automorphisms

The checks enumerate all paths between the selected
finite codes and all chosen elements, all residual cube
maps from dimensions 0..2 to the root dimension 1, and
all endpoint automorphism pairs. The J beta count includes
repeated branch checks under the enumeration. The C2
test is the elementary centre calculation, not a complete
2-groupoid implementation. These are regression tests
of semantic operations, not a type checker, dependent
elaboration, a normalization proof or a full univalent
universe. Run without Python -O.

## References

- Hofmann and Streicher, The groupoid interpretation of
  type theory (1998), https://academic.oup.com/book/41963/chapter-abstract/355193131
  (classical groupoid identity model).
- Intuitionistic Type Theory, Stanford Encyclopedia of
  Philosophy, https://plato.stanford.edu/entries/type-theory-intuitionistic/
  (groupoid identity and universe extensionality).
- XXXVII-STRATIFIED-UNIVERSE.md for the earlier set-valued
  presheaf code classifier and size conditions.

The explicit observation-indexed reformulation above is
our proposed semantic fragment, not a claim attributed
to those sources. No new native declaration, axiom or
manifest expectation in this checkpoint. The previous
XXXVIII-N native modules still require exact-head CI
verification; Python layout verification is also pending.

Verification update: preceding lint job 146124556285 reported E0300
for CompatibleSectionFamily in certificate_realization_gap.ny.
Add its defining module observation_families explicitly; no change
to the obstruction statement or expected result. Combined-head CI
still required.
