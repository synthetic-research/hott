# XXXIX-G — Weak-inverse dependent product transport

Same PR #8. Continue the structural-action investigation of
XXXIX-F, now at the groupoid level rather than discrete set
fibres. Previous exact-head run 47666983013 at 4360cafe passed
191/191 Narya outcomes and lint, with 0/180 layout violations.
No existing source or native test expectation changed here.

## 1. Transport of dependent sections along a weak equivalence

Let F:A->B be an equivalence of groupoids with specified
adjoint inverse G, unit eta:id_A=>GF and counit eps:FG=>id_B.
Let P:B->Gpd be a strict covariant action, not necessarily
constant. A section h of F^*P consists of objects h(x) in
P(Fx) and invertible arrows

    h(l):P(F l)h(x)->h(x')

for l:x->x', satisfying h(id)=id and
h(ml)=h(m) P(Fm)(h(l)). Morphisms of sections are pointwise
vertical arrows respecting these coherence arrows. Denote
this groupoid of sections by Sec(F^*P).

Define an extension T_G h in Sec(P) by

    (T_G h)(y)=P(eps_y)h(Gy)
    (T_G h)(l)=P(eps_z)h(G l)  for l:y->z.

The second formula is well typed: naturality of eps gives
l eps_y=eps_z F(G l), so its domain is precisely
P(l)(T_G h)(y). The coherence equation for h and strict
functoriality of P prove the section laws. On a section
morphism m, use components P(eps_y)m_(Gy); its naturality
follows by the same square. Thus T_G is a functor on the
whole groupoid of dependent sections, not just an operation
on object assignments.

This is a change-of-domain transport for a family P already
defined over B. It is not yet the general structural Pi
rule over arbitrary higher context maps: relating source
and target codomain families by coherent equivalence is a
further input. With a supplied strict fibrewise isomorphism
of actions between a source family and F^*P one can first
apply it to the source section; a merely weak equivalence
of actions requires additional coherence. Nor does this
derive arbitrary P from syntax.

## 2. Evaluation is a comparison path, not cancellation

At an actual input x of A, the extension has value

    (T_G h)(Fx)=P(eps_Fx)h(GFx).

The unit is an arrow eta_x:x->GFx, so the section supplies
h(eta_x). By the triangle eps_Fx F(eta_x)=id_Fx the arrow

    e_x=P(eps_Fx)h(eta_x):
        h(x) -> (T_G h)(Fx)

is vertical in the SAME actual fibre P(Fx). Naturality in
x follows from naturality of eta and eps and the section law
of h; naturality in h follows from the section morphism
equations. This is an invertible natural comparison
id=>F^* T_G. In general its components are not identity
arrows and the object assignments need not be literally
equal.

For a section j of P, the other composite T_G F^* j
has value P(eps_y)j(FGy). The section arrow j(eps_y) gives
the natural comparison T_G F^* j=>j. Hence reindexing
F^*:Sec(P)->Sec(F^*P) is an equivalence of groupoids with
explicit quasi-inverse T_G. In the discrete bijective case
with strict inverse, these formulas reduce to the inverse
input rule of XXXIX-F. This is an ordinary groupoid-level
derivation, not a novelty claim about categorical equivalence.

## 3. Independence of inverse choice WITH evaluation

For a second adjoint inverse G', eta', eps', define

    alpha_y=G'(eps_y) eta'_(Gy):Gy->G'y.

It is natural. The identity eps'_y F(alpha_y)=eps_y follows
from naturality of eps' and its triangle identity. It also
characterizes alpha uniquely, since F is fully faithful.
Consequently the comparison between any three choices
satisfies alpha_23 alpha_12=alpha_13 and identity at a
repeated choice. The triangles similarly give
alpha_(Fx) eta_x=eta'_x (apply faithful F and then eps').

Transport these comparisons into the section groupoids:

    c_y=P(eps'_y)h(alpha_y):
        (T_G h)(y)->(T_G' h)(y).

The domain equation is exactly the counit compatibility
above. Naturality follows from the section law and the
naturality square of alpha; the same proof gives naturality
in the section h. The cocycle law for c follows by applying
the section law to the cocycle for alpha and using the
counit compatibility to align the lifted arrows.

Crucially, e'_x=c_(Fx)e_x, not just separate existence of
two evaluation isomorphisms. Indeed, substitute the
definitions of c and e, use eps'_Fx F(alpha_Fx)=eps_Fx
to combine their dependent actions, then use
alpha_Fx eta_x=eta'_x. Thus changing inverse choices
preserves the evaluation comparison coherently.

This proves independence up to specified invertible
transformation with a strict cocycle in this presentation.
It does not equate chosen inverses judgmentally, or assert
a strict choice of inverses compatible with all context
substitutions. In higher dimensions the cocycle itself
will generally be coherence data rather than a literal
equality. An arbitrary dependent syntax must generate
those coherences; the groupoid argument alone cannot do so.

## 4. Executable calibration

weak_pi.py uses connected groupoids with r=1 or 2 objects,
Hom(i,j)=C3, and maps with arbitrary object functions,
invertible scale a and offsets b_i (b_0=0). The arrow
action is a*l+b_j-b_i modulo 3, as in XXXIX-B. It enumerates
all equivalence maps in both directions between unequal
object counts, all adjoint inverse choices (including
counits), and all sections in the chosen dependent family.
Given a quasi-inverse with inverse scale, each possible
counit has components c minus the offsets of FG. The
first triangle forces the unit by full faithfulness of F;
both triangles and naturality are checked.

The dependent family at base object y is a copy of the
three-object connected cyclic groupoid, with objects
indexed by (y,label). A base arrow l:y->z sends label
x to x+l modulo 3 in the fibre at z, and preserves
the label of each vertical arrow. This is a strict
nonconstant action: its action on objects can be
nontrivial even for a loop. A section over F chooses
one label at each source object and a coherence-arrow
label at each source arrow. The latter must be additive
under composition. In these connected cyclic groupoids
such assignments are precisely arbitrary scale in C3
(including zero) and normalized offsets, by factoring
arrows via object 0. Vertical transformations are
specified by their arrow labels between the appropriate
fibre objects. Their naturality equation reduces to
equality of sums of labels; sources and targets are
determined by the actual section objects and base arrow.
Thus the finite example has actual groupoid-valued
dependent fibres and weak domain inverses, not just
finite sets with a permutation action.

Locally executed with assertions enabled:

    216 triangle components
    3240 evaluation comparisons (3024 nonliteral)
    20412 inverse-choice comparisons
    4212 inverse comparison cocycles
    37908 evaluation/choice compatibility checks

Here nonliteral means the evaluation transformation is
not represented by literal identity (at least one object
label changes or at least one vertical component is
nonzero). Comparison cocycles count triples of adjoint
choices before transport to sections; the section cocycle
is proved algebraically above, not separately counted by
the experiment. Compatibility checks compare components of
the two evaluations after changing inverse choice.
The counterexample omitting P(eps) gives a different
dependent object label, so cannot be treated as the
specified dependent transport merely because it lies
in an equivalent fibre. No claim of an uninhabited type
or a contradiction is made from this omission.

This script uses trusted generated finite data and
assertions, not a hardened checker of arbitrary user
syntax. It does not test arbitrary fibre actions,
groupoid-valued universe J, or external cube restriction.
The general categorical formula is justified independently
of these finite tests.

## 5. Next obligation: structural action at the next level

The key interface now includes section coherence,
evaluation comparisons and compatibility of inverse
choices. The next step is to make transport coherent
also under a natural isomorphism F=>F' of the domain
equivalences and to derive the composition comparison
for successive equivalences, including its associativity
law. In particular the universe identity square of
XXXIX-B should act on these section groupoids; mere
object-level weak inverse selection is insufficient.

For full dependent action synthesis one also needs
a coherent map between varying codomain families,
not simply a shared target family P. The correct
invariant is a coherent equivalence of section objects
over the actual generalized contexts, compatible with
both their inner identities and observation restrictions.
Only after that can we evaluate whether the structural
approach generates the higher coherence from syntax,
rather than assumes it as semantic input. No claim of
unrestricted computational univalence or a general
normalization theorem; native comparison realization
remains a separate unsolved obligation.

## Verification

Previous exact-head CI passed both check and lint.
New weak_pi.py executed locally; exact committed
SHA-256 Git blob must match the tested bytes before
push. New Python layout and combined-head CI pending.
No native declarations, axioms, proof holes or changed
test expectations.
