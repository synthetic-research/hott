# XXXIX-B — Higher inner identity and coherent reflexive contraction

Continue XXXIX-A, same PR #8. This is an independent external
calibration, not a solution of native Narya realization. The
preceding exact head a8ddf775 passed 191/191 expected Narya
outcomes in run 47663564446, including the symbolic certificate
and the generic certificate-realization obstruction. Its
remaining layout diffs are applied in this increment.

## 1. The next vertical level needs weak inverses

Consider the (2,1)-category of small groupoids, functors and
natural isomorphisms. Restrict its 1-cells to equivalences;
all 1-cells then admit weak inverses, and all 2-cells have
strict vertical inverses. This is a bigroupoid, not in general
a strict 2-groupoid with strictly invertible 1-cells.

The intended path groupoid between A and B is Eq(A,B):
objects are equivalence functors A->B, morphisms are natural
isomorphisms. It retains the two automorphisms of id_BC2 from
XXXIX-A. In particular, merely allowing strict isomorphism
functors as paths would be too restrictive. A connected
groupoid with r objects and hom sets C_n is equivalent to
the one-object groupoid B C_n for every positive r, but
the two are not isomorphic for r != 1. Choosing skeletons
does not give a strict substitution-stable operation for
arbitrary dependent types.

For the next observational universe, consider groupoid diagrams
on (C/n)^op at each stage n, pseudonatural equivalences
as 1-arrows, and invertible modifications as 2-arrows.
Precomposition along slice functors gives restriction of
all three kinds of data and commutes with cube composition.
This describes candidate vertical identity data and their
restriction, not a verified classifier of dependent 2-types.
In particular, the relevant universal family needs coherent
transport along equivalences, not merely restriction of
strict set-valued families. Size levels and truncation levels
must remain separate.

## 2. The reflexive contraction becomes pseudonatural

At the groupoid-code level (ignoring cube variation for
the moment), form the equivalence-arrow 2-context T:

  objects: t=(A,B,F:A ~ B);
  1-cells t->t': (u:A~A', v:B~B',
                  theta:v F => F' u);
  2-cells between (u,v,theta) and (u',v',theta'):
        alpha:u=>u', beta:v=>v',
        theta' (beta F) = (F' alpha) theta.

All displayed 2-cells are invertible. A composite of squares
(u,v,theta) and (u2,v2,psi) has comparison
(psi u) (v2 theta), from v2 v F to F'' u2 u.
Associativity follows from associativity of functor composition,
whiskering and vertical composition, and interchange.
The 2-context is a bigroupoid: for each square choose
adjoint quasi-inverses of u and v, and paste the inverse of
theta with their unit/counit to give the inverse square.
The same triangle identities give its equivalence to identity
squares. This is an ordinary equivalence-arrow construction.

Let r:T->Codes select A, and i insert (A,A,id_A).
Then r i=id strictly. At a triple t let
  k_t=(id_A,F,id_F):i r(t)->t.
For f=(u,v,theta):t->t', the two 1-cells f k_t and
k_t' i r(f) have second components v F and F' u.
They are related by the 2-cell (id_u,theta). Its required
square equation is exactly the defining theta equation.
For composed f and f2, the two such naturality cells paste
to (id_(u2 u),(psi u)(v2 theta)), the cell for the composite.
For a 2-cell between squares, the naturality axiom is precisely
the displayed equation for alpha,beta. At reflexivity k
and its comparisons on reflexive-context arrows are identities.
Thus k is a pseudonatural equivalence i r => id_T, rather
than the strict natural isomorphism of XXXIX-A.

This gives an actual coherence calculation underlying higher
identity elimination: for a supplied covariant dependent
transport pseudofunctor P on T and coherent branch d on i,
transport d(r t) by P(k_t). Along f the required comparison
uses P's compositors, P(id_u,theta) and the branch coherence.
Their composition is governed by the pasting equation above
and the pseudofunctor laws. At reflexive t, P(k_t) is P(id);
it is strictly the branch for a normal action, otherwise
identified by the unitor. This describes the semantic
transport of the branch with its coherence, not a judgmental
J rule for arbitrary syntax. In particular a chosen family of
quasi-inverses, arbitrary dependent elimination, strict
substitution and strict beta for an entire type theory still
require a split comprehension / coherence construction.
There is no claim of general decidable conversion or a
2-dimensional normalization theorem.

For strict cube diagrams and pseudonatural transformations,
the pointwise square formulas restrict along precomposition:
identities, composition, whiskering and modifications restrict
pointwise. No theorem is asserted here that every such
diagram admits chosen weak inverse and dependent actions
strictly commuting with all cube substitutions. The executable
calibration below tests the vertical part only.

## 3. What happens to the marked finality argument?

The old Set-valued proof cannot turn mere contractibility of
groupoid-valued local fibres into literal singleton sets.
There is nevertheless a useful conditional homotopy-level
replacement. Suppose an infinity-category of contexts over S
with terminal object 1 has the needed coherent adjunction
D left adjoint to R, and the marked signature is equivalent
as a functor to H(X)=O x R X. If O is terminal up to equivalence,
then H(1) is terminal up to equivalence. Equip 1 with the
canonical coalgebra map 1->H(1). For any coalgebra X, the
space of underlying maps X->1 is contractible and the space
of comparison homotopies between the two maps X->H(1) is
contractible. Equivalently the coalgebra mapping space is
the homotopy equalizer of those maps between contractible
mapping spaces. Hence 1 is final as a coalgebra in this
homotopy-coherent setting. This uses the definition of
coalgebra with a coherent morphism square, not strict
equality of its chosen data. No omega-limit argument is
needed for this terminal-local case.

This is conditional on the existence of the enriched
signature, adjunction and coherent coalgebra category.
In particular the old ordinary j_* and Pi_q constructions
do not by themselves establish that coherent adjunction,
or that the actual comparison signature remains terminal
up to equivalence with inner identity. The dependent
transport, complete local tuple contraction and recursive
child data must be reinterpreted. Even if successful,
this would establish homotopy-terminal semantics, not
a native Narya filler or a strict computational rule.

## 4. Executable vertical calibration

higher_identity.py represents the connected cyclic
groupoid with r objects and hom(i,j)=Z/n, composition by
addition. An equivalence from r to s objects is specified
by an arbitrary object map f, a unit a modulo n, and
offsets b_i with b_0=0; its arrow action is

    x:i->j |-> a*x+b_j-b_i.

Every hom map is bijective and every target object
is isomorphic to every other, hence this is fully faithful
and essentially surjective. Conversely such an equivalence
has this form, by fixing the zero arrow from object 0
to each i and its action on the loop group at 0.
A natural isomorphism from F to G requires equal scales
(by naturality at loops) and is uniquely determined by
its component t at object 0, with component at i given
by t+b_i^G-b_i^F. The script checks the naturality equation
on every arrow. Vertical composition is componentwise
addition, left whiskering applies the functor to the
component, right whiskering selects the source object.

There is an explicit adjoint inverse G to F: send every
target object to 0, use the inverse scale and zero offsets.
The unit id=>GF has labels a^{-1} b_i and the counit
FG=>id has zero labels. On the first triangle, applying
F to the unit component subtracts b_i and adds a*a^{-1}b_i,
giving zero; on the second, both labels are zero.
Thus weak inversion is computational in this fragment.

The exact locally tested script produced:
    4 equivalences between unequal object counts; 68 triangles
    1152 higher squares; 165888 pasted squares; 1296 interchange checks
    C2 retains two 2-loops; strict isomorphism of groupoids is insufficient

The enumeration uses one- and two-object C3 groupoids,
all equivalence functors in the selected directions,
all natural isomorphisms on the selected squares, and
one-object C2 for the loop test. Pasted-square checks
validate typing and naturality of the composite 2-cell;
interchange checks compare the two whiskering orders.
These are not tests of arbitrary dependent motives,
cube substitutions, or a full bicategorical model.
No new native declaration or changed manifest.

## 5. Next objective

Develop the split dependent action, including explicit
transport coherence at the universe and a test of dependent
elimination for a nontrivial 2-cell. Compare the
observational formulation with established 2-dimensional
semantics before claiming a new calculus. In particular
avoid equating a bigroupoid path model with an unbounded
univalent hierarchy: the universe of groupoids is already
a 2-type, not a groupoid. The next level requires yet
higher identity. A uniform mechanism, not merely repeated
finite truncations, remains the ultimate goal.

Background: the classical groupoid model (see
https://plato.stanford.edu/entries/type-theory-intuitionistic/)
and Ahrens et al., Bicategories in univalent foundations,
https://doi.org/10.1017/S0960129522000032
give relevant context for local and global univalence and
pseudotransformations. Our explicit square and cyclic
groupoid calculations are not claimed as novel results of
bicategory theory. The relation to marked observation
programs remains an open research problem.
