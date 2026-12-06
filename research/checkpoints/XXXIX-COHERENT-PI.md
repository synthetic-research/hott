# XXXIX-H — Coherence of dependent section transport under domain changes

Same PR #8. Continue the weak-inverse formula of XXXIX-G.
Previous exact-head run 47667657455 at e530a294 passed 191/191
Narya outcomes and 0/180 Narya layout violations. Lint failed
on six Ruff formatting hunks in weak_pi.py; applied exactly.
This increment is external, with no native declarations changed.

## 1. Changing the equivalence itself

Let F,F':A->B be equivalences with adjoint inverse data
(G,eta,eps), (G',eta',eps'). Let theta:F=>F' be a natural
isomorphism and P:B->Gpd a strict covariant dependent action.
There is a functor S_theta:Sec(F^*P)->Sec(F'^*P):
on section objects use P(theta_x)h(x), on the coherence arrow
at l:x->z use P(theta_z)h(l). The typing equation is
F'(l) theta_x=theta_z F(l). On section morphisms use P(theta_x).
Identity and vertical composition are strict by functoriality.

The comparison of inverses is not the comparison of XXXIX-G
with theta forgotten. Define alpha:G=>G' uniquely by

    eps'_y F'(alpha_y) theta_(Gy) = eps_y.

Existence and uniqueness are by full faithfulness of F':
lift (eps'_y)^-1 eps_y (theta_(Gy))^-1. Naturality follows
by applying faithful F' to the naturality equation, then
using the naturality of the two counits and theta.
This is the adjoint mate of theta^{-1} in the chosen orientation.
With theta=id it recovers the previous inverse-choice comparison.
If psi:F'=>F'' and beta:G'=>G'' is its mate, then beta alpha
is the mate of psi theta: substitute both defining equations
and use naturality of theta or psi to move the middle component.
Uniqueness proves the cocycle, including identity. Thus this
comparison retains actual 2-cell information rather than only
the endpoint equivalences.

## 2. Section comparison and evaluation compatibility

Write T_F for the extension of XXXIX-G using the chosen
adjoint data. There is a natural isomorphism of section functors

    c: T_F => T_F' S_theta

with component at y on h given by

    c_y = P(eps'_y theta_(G'y)) h(alpha_y).

To check its domain, naturality of theta gives
theta_G'y F(alpha_y)=F'(alpha_y) theta_Gy.
The mate equation therefore identifies the applied domain
action with P(eps_y). The codomain is exactly the new
extension. Naturality in y and in h is the section law
applied to the naturality of alpha. The cocycle of mates,
the section composition equation, and the typing equation
above give the corresponding cocycle for c, with S_theta
composed as needed. This is the groupoid-level coherence
of transport under vertical composition of domain 2-cells.

The evaluation comparison also respects theta. At x let
j=T_F h, j'=T_F' S_theta h, e_x:h(x)->j(Fx) and
e'_x:P(theta_x)h(x)->j'(F'x) be the previous evaluations.
The correct equation in P(F'x) is

    e'_x = c_(F'x) j(theta_x) P(theta_x)(e_x).

Here j(theta_x) is the SECTION coherence arrow, not just
the value of j at a different object. To verify the
equation, put y=F'x. The underlying source-domain path
of the right side is alpha_y G(theta_x) eta_x. It equals
eta'_x: applying F' and composing with eps'_y gives the
identity, using naturality of theta, naturality of eps
and both adjunction triangles. Faithfulness of F' gives
the asserted equality. Equivalently, use the mate equation
eps'_y F'(alpha_y) theta_Gy=eps_y and naturality of eps
to compute eps'_y F'(alpha_y G(theta_x) eta_x)=id_y.
The section law and strict P align the dependent actions
and give the displayed evaluation equation. This extends
the inverse-choice compatibility from XXXIX-G to actual
transformations between distinct equivalences.

## 3. Successive changes of domain

For H:B->C with adjoint inverse K, unit nu and counit
delta, the composite HF has inverse GK with

    eta^HF_x = G(nu_(Fx)) eta_x,
    eps^HF_z = delta_z H(eps_(Kz)).

These are the usual composite adjunction data; the triangle
identities follow from naturality and the original triangles.
For strict P:C->Gpd and h a section of (HF)^*P, first
extend along F using H^*P, then extend along H using P.
The resulting section at z has value

    P(delta_z) P(H(eps_(Kz))) h(GKz),

which is precisely extension using the composite counit.
The same calculation applies to coherence arrows and
section morphisms. Thus the composite extension agrees
strictly for this *composite choice* of adjoint data and
strict family action. It need not agree literally with an
independently selected inverse of HF. In that case use the
unique counit-compatible comparison of XXXIX-G.
The composite adjoint data are associative as functors and
natural transformations in this strict setting, by
associativity and functoriality. For a third equivalence
the two bracketings yield the same composite unit and
counit. If independently chosen inverses are used, the
comparison cocycle supplies the associativity equation:
both pastings respect the counit and hence agree by
faithfulness. These arguments concern vertical domain
changes and sequential domain changes with a shared target
family; a full pseudofunctor for varying dependent families
also needs horizontal compatibility of transformations,
coherent fibre equivalences, and their comparison cells.
We do not assert the whole of that construction here.

## 4. Executable calibration

coherent_pi.py uses the connected cyclic groupoids and
dependent family of XXXIX-G. It enumerates all equivalences
1->2 objects, all natural isomorphisms between them, all
chosen adjoint inverses on each side, and all sections
over the source of those equivalences. It computes the
mate by the faithful inverse hom map and checks naturality,
the defining counit equation, and the section comparison.
The evaluation check compares both actual component labels
of the above equality of vertical arrows in the same
fibre (the endpoint objects are determined by the two
well-typed section formulas). The cocycle test ranges over
all third equivalences and transformations in this
direction, using one adjoint choice for that third
equivalence; it is not an exhaustive enumeration of all
triples of inverse choices. The composite experiment
ranges over equivalences 1->2->1 and all first and second
adjoint choices, uses the nonconstant pulled-back action
for the first extension, then compares complete section
records. Associativity tests add a third 1->2 equivalence
with its first adjoint choice and compare composite data.
A separate regression checks that a nonidentity theta
from F to itself gives a nonidentity mate even when
the same adjoint choice is used at both ends.

Local execution with assertions enabled:

    1944 mates; 17496 section comparisons; 17496 evaluation squares
    11664 mate cocycles; 11664 composite transports; 5184 adjoint associativity
    nontrivial theta retained

This is a finite calibration of the mathematical formulas,
not a proof by testing, arbitrary family type checker,
or general dependent-action synthesis. Like weak_pi.py,
the family action translates object labels by base-arrow
labels and preserves vertical-arrow labels. In particular
the tests do not exercise a nontrivial action on vertical
arrows themselves, arbitrary weak family actions, or the
semicartesian observation restriction. The code uses
assertions and generated data, not an untrusted parser.
The new script was executed locally and its exact Git blob
checked before updating the branch; formatting and CI on
the combined head remain pending.

## 5. Next objective and research boundary

The next necessary step is to let the codomain family
vary: given an equivalence F:A~B and a coherent fibrewise
equivalence Q=>F^*P of groupoid actions, construct the
dependent section equivalence, its evaluation comparison,
and its compatibility with squares that also transform
the fibrewise equivalence. In the strict natural case
postcomposition by the fibrewise functors followed by
T_F is immediate; the substantive case is pseudoaction
and pseudonatural equivalence with nontrivial comparison
arrows. It should also be tested on a family with an
action on vertical morphisms, not only translations of
object labels. This is a precise missing interface rather
than a claim of new general bicategory theory.

The computations so far calibrate established adjunction
and mate calculus in the chosen independent representation.
They do not provide a dimension-uniform *syntax* of coherent
actions, general universe J or decidable conversion.
The truncation barrier of XXXIX-C still applies.
Native comparison realization remains open; no new axiom,
hole or Narya test expectation introduced.
