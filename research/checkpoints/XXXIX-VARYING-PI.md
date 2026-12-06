# XXXIX-I — Varying dependent families and coherent evaluation

Same PR #8. This extends XXXIX-G/H to a varying codomain.
Previous run 47668482915 at 1e07a372 reported 0/180 Narya
layout violations and five Ruff formatting hunks in
coherent_pi.py; apply exactly. Its mathematical check was
still running at inspection. This is external mathematics,
not a new native rule.

## 1. Fibrewise equivalences induce equivalences of sections

Let Q,R:A->Gpd be strict covariant actions on a groupoid A.
A pseudonatural transformation K:Q=>R consists of functors
K_x and invertible comparisons at l:x->z,

    lambda_l:R(l) K_x => K_z Q(l).

Use the identity comparison at id, and at ml the composite
lambda_m Q(l) after R(m) lambda_l. These are data and laws,
not equations that can be inferred from object assignments.
Suppose each K_x is an equivalence. For a coherent section
h of Q define K_*h by

    (K_*h)_x = K_x h_x,
    (K_*h)_l = K_z(h_l) lambda_l(h_x).

The arrow is in R(z) with source R(l)K_x(h_x).
Naturality of lambda and its composition law give the
section composition equation. For a section morphism use
K_x on its component. Naturality of lambda proves that
these components satisfy the section morphism equation.

The functor K_* is fully faithful. Given a section morphism
between the images, lift each component uniquely by full
faithfulness of K_x. Its naturality follows by applying
faithful K_z to the desired section equation and using
the two lambda comparisons.

It is essentially surjective, with explicit lift using
chosen fibre inverses: given j in Sec(R), choose h_x and
v_x:K_x h_x ~ j_x. For each l:x->z lift the arrow

    v_z^-1 j_l R(l)(v_x) lambda_l(h_x)^-1

through the bijection on hom sets of K_z, to obtain
h_l:Q(l)h_x->h_z. Apply K to the identity/composite section
equations; the defining lift, naturality of lambda and
the composition laws of j and lambda prove them. Faithfulness
then gives the equations in Q. The v_x are exactly the
components of a section isomorphism K_*h=>j. Thus K_*
is an equivalence, not merely a map on objects. This proof
uses the actual fibre maps and their comparison arrows.

A modification m:K=>K' induces a natural transformation
of section functors with component m_x(h_x). Its section
naturality is the modification equation evaluated at h_x
together with naturality of m_z on h_l. Identity and
composition of these transformations are componentwise.

For pseudofunctorial Q,R (rather than strict actions), the
same statement follows using their Grothendieck groupoids:
objects (x,u), arrows over l given by a vertical arrow
Q(l)u->v, composed using the supplied compositor. The
pseudonatural transformation gives a functor over A by
the same lambda formula. A coherent section is a functor
splitting the projection, and a section morphism lies over
identity. Full faithfulness on each fibre and the comparison
lambda give unique lifting of arrows over each l between
chosen lifts. The argument for essential surjectivity above
can then be expressed as lifting v_z^-1 j(l) v_x in the
total category. Functor laws follow by uniqueness of the
lift. This supplies a proof with nontrivial compositors
as semantic inputs, not a strictification theorem or a
syntax generating them. The experiment below restricts
to strict actions with non-strict pseudonaturality.

## 2. Combine fibre equivalence and domain equivalence

Take an adjoint equivalence F:A~B, inverse G, unit eta
and counit eps, and P:B->Gpd. For K:Q=>F^*P as above set

    E_(F,K) = T_F K_* : Sec(Q) -> Sec(P).

Each factor is an equivalence by section 1 and XXXIX-G.
In the strict action presentation the evaluation formula is

    E_(F,K)(h)(y) = P(eps_y) K_(Gy) h_(Gy).

The comparison K_x h_x -> E_(F,K)(h)(Fx) is the previous
unit evaluation e on the section K_*h, so it includes
lambda_eta and K_GF(x)(h_eta). It cannot generally be
computed merely by applying a fibre equivalence to the old
value at a chosen inverse input.

For a pseudofunctorial P the extension along F can instead
be described by lifting G to a section of the pulled-back
Grothendieck groupoid and transporting it along eps.
Equivalently, the total functor from the pulled-back
groupoid into the target groupoid over F is an equivalence
(fully faithful by the bijection on base arrows and the
fibre hom sets, essentially surjective by eps and fibre
transport). The induced functor groupoids of sections are
equivalent using this equivalence of total groupoids and
the base equivalence; a weakly commuting section can
be made strictly commuting by transport along its base
isomorphism, since the projection is an isofibration.
This is a semantic equivalence using chosen transports,
not a proof of strict computational beta for a general
pseudofunctorial syntax. Below we give the explicit
comparison equations only for strict P,Q.

## 3. Combined domain/fibre square

Let theta:F=>F' and m:P(theta) K=>K' be an invertible
modification of pseudonatural transformations into F'^*P.
Put r=K_*h, r'=K'_*h and m^h:S_theta r=>r' for the
induced section morphism. Let c be the domain comparison
of XXXIX-H. The actual comparison of dependent section
functors is

    C = T_F'(m^h) c : E_(F,K)(h) -> E_(F',K')(h).

At y its first component is the old mate formula
P(eps'_y theta_G'y) r(alpha_y), and its second component
is P(eps'_y) m_(G'y)(h_(G'y)).
Their composite is vertical in P(y). This includes
the actual modification as well as the change of inverse.

If j=E_(F,K)h and j'=E_(F',K')h, write e and e' for
evaluation from r(x) and r'(x) respectively. Naturality
of the XXXIX-G evaluation in the section morphism m^h,
combined with the XXXIX-H evaluation square, gives

    e'_x m_x(h_x)
      = C_(F'x) j(theta_x) P(theta_x)(e_x).

The left and right start at P(theta_x)K_x h_x and end
at j'(F'x); this is equality of vertical arrows in
P(F'x). For successive modifications at fixed domain,
the comparison is functorial by composition of section
morphisms. For successive domain changes, the cocycle of
XXXIX-H and naturality in the section morphisms show that
the combined comparisons paste vertically. This does not
claim a full horizontal coherence theorem for arbitrary
composite pseudofunctorial base changes, nor uniform
higher coherence beyond groupoids.

## 4. A nontrivial action on vertical arrows

varying_pi.py uses A=B C3 and B the connected two-object
groupoid with homs C3. F selects either B object and
acts on arrows by a*l, with a=1 or 2. The inverse has
one object and an offset b on the two source objects.
The counit components are (c,c-a*b); the unit at the
single source object is -a^-1 eps_F(*). These satisfy
the triangle identities by direct modular arithmetic.

P at each B object is the connected three-object
groupoid with homs C7. A base arrow l rotates the
object label by l mod 3 and acts on vertical arrow
labels by mult(l)=2^l mod 7. Since 2^3=1 mod 7,
this is a strict action with genuinely nonidentity
action on morphisms. Q has one object in its fibre,
with homs C7 and action by mult(a*l). The fibrewise
equivalence K selects object k and multiplies vertical
labels by s in C7^*. Its pseudonatural comparison at l
has label (1-mult(a*l))*t and source k+a*l, target k.
Naturality follows from commutation of the two scalars;
the twisted cocycle law follows from multiplicativity
of mult. A section of Q has coherence labels
(1-mult(a*l))*h. These exhaust such sections since
1-mult(a) is invertible mod 7. Postcomposition by K
therefore gives labels (1-mult(a*l))*(t+s*h).

Changing F by theta and K by a modification labelled m
uses s'=mult(theta)*s and t'=mult(theta)*t+m. The new
selected object can differ from k+theta: the actual
modification arrow connects them. The coboundary
equation gives the modification coherence. The combined
comparison and evaluation use the full mult action on
vertical arrows, not just translation of object labels.
All morphism labels are typed by their source and target
objects, since each hom set is the same C7. The test
verifies the full twisted composition equations.

Local Python 3.13 execution with assertions enabled:
    10584 section checks; 10584 lifted sections;
    74088 morphism checks
    127008 combined domain/fibre evaluation squares;
    nontrivial action mutation rejected

The enumeration covers both F scales and object choices,
all nine adjoints, all three K objects, two selected K
scales (1 and 3), all seven comparison and section
parameters. Each combined square varies the new F object
and all three theta labels, two modification labels and
one changed adjoint. The lift checks are for restrictions
of the generated sections, not all possible target
sections; essential surjectivity is the general proof
in section 1. The nonliteral comparison is needed even
on the object level: K(h(1)) alone has the wrong source
when P(F(1)) rotates the selected object. A separate
negative probe shows that replacing mult by identity in
the section law makes the actual loop composition fail.
These are explicit algebraic regressions, not a general
checker of pseudoactions, user syntax, or cube restrictions.

## 5. Research decision

The groupoid-level structural formulas are now reasonably
complete for a supplied equivalence and supplied coherent
fibre action. They explain exactly what data a dependent
product must use, but they do not generate those data
uniformly across the full type grammar and all higher
dimensions. In particular, groupoid-valued pseudofunctors
do not yet model a universe classifying arbitrary
higher types. Merely extending the cyclic experiments
would not remove the truncation barrier of XXXIX-C.

The next step should formulate an abstract local action
interface using equivalences of total dependent contexts
and homotopy-coherent section spaces, then isolate the
syntactic rules needed to *construct* those equivalences
from Pi, Sigma, Id and the universe rather than supply
them as semantic input. In particular distinguish a
computable local action program with checkable coherence
from arbitrary semantic transport or an assumed
univalent universe. The marked observation product can
then test closure of such a proposed local calculus, not
supply its missing local homotopy. No native realization,
full computational univalence or normalization theorem.

## Verification

No native declaration, axiom, proof hole or test expectation
changed. New varying_pi.py locally executed; compare exact
Git blob with tested bytes before push. Combined-head CI
and Python layout verification remain required.
