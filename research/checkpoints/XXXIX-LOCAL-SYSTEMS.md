# XXXIX-L — Transportable local systems and a universe obstruction

Same PR #8. The exact preceding head f265604a passed both
check and lint in run 47670769644 (191/191 pinned Narya
outcomes, 0/180 Narya layout violations). This increment
tests a sufficient admissibility condition for the relative
gluing construction of XXXIX-K. It establishes structural
closure and transport, then proves that the same condition
is too strong for a universe, even at the set level.

## 1. Admissible local systems

Keep the raw Set-valued presheaf contexts Gamma on C, our
binary semicartesian cube category (constants and distinct
variables, no contraction of axes). A family A over Gamma
is a presheaf on el(Gamma). Call it restriction-invertible
if for every gamma in Gamma(n) and beta:m->n the map

    A_gamma -> A_(gamma beta)

is a bijection. For an algorithm also supply computable
inverse restriction maps, with the inverse equations;
arbitrary semantic bijections need not be executable.
The examples below are finite explicit maps. This is the
ordinary local-system condition on a category of elements:
such a family factors through its groupoid completion.
It inverts ALL observation restrictions, not just the
chosen paths of an intended inner identity calculus.
This is a deliberate trial condition, not our final
definition of admissible type.

Pullback along any context map preserves the condition
because the induced restriction is an existing restriction
of A. For A over Gamma and B over Gamma.A, both satisfying
the condition, the actual lifted input restriction has
first component x -> a_beta(x), and let b_(beta,x) be
the B restriction at that actual lifted arrow. Then

    Sigma_beta(x,y) = (a_beta(x), b_(beta,x)(y))
    Pi_beta(h)(x') = b_(beta,a_beta^-1 x')(h(a_beta^-1 x')).

These maps are bijections: invert the domain and fibre
maps in the sum, and invert the corresponding function
transport in the product. Their identity, composition,
evaluation and abstraction laws follow as in XXXIX-F,
now for the actual (not necessarily invertible) base
substitutions. The formulas give the ordinary dependent
sum and dependent product in the RAW presheaf slices
on these inputs. For the product, a natural section
of the pulled-back family over a generalized gamma
and all its restrictions is uniquely determined by
its value at id_n for each x in A_gamma: every input
at beta has a unique preimage under a_beta, and the
section equation forces the output by b_(beta,x).
Conversely the displayed formula defines that section
and all its restrictions by the composition equation.
Thus the pointwise function representation is canonically
isomorphic to the ordinary dependent product in the slice.
No finite enumeration is needed for the mathematical
proof. This is not a general normalization theorem.

The relative diagonal identity family for two sections
has singleton fibre when the endpoint values are equal,
empty otherwise. Its restriction is bijective because
a_beta preserves and reflects equality. This is discrete
set identity, with the ordinary diagonal J (the total
identity context is isomorphic to the original context).
It is NOT identity defined by arbitrary raw lines.
Unit and Empty are local systems. All these constructions
are stable under substitution and introduce no fresh
admissibility assumption for the composite type.

Finally the strict glue of XXXIX-K is a local system
whenever its base is: each new restriction is conjugate
to a bijection by u_source and u_target. Its inverse is

    u_source^-1 A(beta)^-1 u_target.

Strict boundary beta and arbitrary substitution follow
from the previous proof. These formulas synthesize
restriction actions and inverses from the constructor
data. They do not require assuming equivalence induction
as a general rule.

## 2. Canonical line transport and restricted elimination

For a generalized line q in Gamma(n+1), let d_0,d_1:n->n+1
be the two inclusions fixing the new coordinate. For a
local system P, its actual endpoint restrictions r_0,r_1
from P_q to P_(q d_0), P_(q d_1) are bijections. Define

    tr_q = r_1 r_0^-1.

For a parameter substitution beta:m->n extend it by a
fresh coordinate to beta+:m+1->n+1. The two endpoint
squares d_e beta = beta+ d'_e commute. Functoriality and
inverse cancellation give the transport square

    P(beta at endpoint 1) tr_q
      = tr_(q beta+) P(beta at endpoint 0).

If q is a degenerate line q0 weakened along the projection
n+1->n, both endpoint restrictions are inverse to the
same weakening restriction, so tr_q is identity. This
is a strict reflexive computation in the given data.
There is no need for a diagonal, connection or reversal
map in C.

Apply this to the raw equivalence-singleton contraction
c:E_A x I -> E_A of XXXIX-K, for a fixed global A and
strict isomorphism pairs. For a generalized point z
of E_A at n, weaken z to n+1 and use the last coordinate
to obtain q=c(z weakened,last coordinate). Its endpoints
are the reflexive pair and z. For a supplied local-system
motive P over E_A and a natural branch d on the reflexive
section, set J_c(d)(z)=tr_q(d at stage n).
The transport square gives naturality in z, and the
degenerate-line computation gives strict reflexive beta.
The same proof works over an external parameter context
using relative weakening and the corresponding branch.
This constructs restricted equivalence elimination
for ALL motives in this admissibility class, including
those produced by the structural operations above.
It does not prove a universe is in that class. In
particular the sieve motive of XXXIX-K is excluded:
its restrictions from a nonreflexive contraction line
to the reflexive endpoint cannot be bijections.

## 3. Obstruction: every admissible closed universe is constant

If U is itself a local system over the terminal context,
write !_n:n->0 for the unique map (empty tuple). Each
U(!_n):U(0)->U(n) is bijective, and the identities
!_m=!_n beta make these bijections a natural isomorphism

    constant(U(0)) ~= U.

Consequently the two endpoint restrictions U(n+1)->U(n)
coincide (both are inverse to weakening), and every raw
line in U is degenerate. If El over U is admissible, its
transport along every such line is identity in the
corresponding decoded fibre. This cannot represent a
nonidentity automorphism by a computational raw universe
path. Enlarging the size level does not affect the proof.
The raw classifier of XXXIX-K is not admissible: even
locally constant families over I can differ in their
chosen interior labels and restriction maps while having
identical endpoint restrictions. For example use a
constant two-element family and relabel only generalized
points whose I-coordinate is a variable, by the strict
conjugation formula. The two codes restrict to the same
code at 0 but differ at id_I. Thus the code restriction
U(1)->U(0) is not injective for that raw classifier.

There is a stronger obstruction that does not depend
on this particular presentation of code syntax.

## 4. No admissible classifier, even up to isomorphism

Form the raw circle presheaf S as the pushout identifying
the two endpoint subobjects of y_1 with one vertex
(coequalizer of the two maps 1 -> y_1). At stage n its
points are a vertex * and the n coordinate variables.
A restriction of a variable either remains a variable
or lands at the vertex; the two constant cases 0 and 1
both land at that SAME vertex.

Define a local system M over S, with two-element fibre at
every generalized point. Restriction is identity except
when a variable becomes constant 1, when it swaps the
two elements. At the vertex all restrictions are identity.
These maps compose: a variable can become constant only
once, and all later restrictions of the vertex are
identity; a variable-to-variable substitution preserves
the eventual constant. Thus M is an admissible family
in every dimension, with explicit inverse restrictions.

The two face maps of the generic 1-cell have the same
base endpoint but act as id and swap on M. Transport
around this loop is swap. This is an invariant under
natural isomorphism of families: such an isomorphism
conjugates monodromy by its value at the common vertex.
In particular M is NOT isomorphic to a constant family
(the naturality squares at the two endpoints would
force a bijection p with p swap=p).

Suppose U over the terminal context and El over U are
both admissible, and suppose they classify all small
local systems, even only up to natural isomorphism after
pullback. U is naturally constant by section 3.
Any code map S->U is constant in that identification:
every point restricts to the unique stage-zero vertex,
and restrictions in constant U are identities.
Over each constant code the pulled-back El is a closed
local system, hence constant up to isomorphism by the
same argument as section 3. Its further pullback to S
has trivial monodromy. It cannot classify M.
This contradicts the proposed classifier property.

The obstruction already uses a finite two-element fibre
and a single loop, so no issue of large universes or
higher homotopy is responsible. It is stronger than the
observation that the chosen raw code representation is
not restriction-invertible. Even replacing that raw
classifier by an equivalent classification scheme in
the SAME raw presheaf contexts cannot solve the problem
while requiring U and El to be admissible in this sense.
This is not a no-go theorem for local systems classified
by a groupoid/space-valued universe or for Kan fibrancy.
It rules out this particular all-restriction invertibility
condition plus a closed internal set-valued universe
classifying these families over arbitrary raw contexts.

## 5. Executable calibration

local_systems.py represents S(n) by 0 for its vertex and
2..n+1 for its variables. The formula for M restriction
is xor by the event variable->constant 1. The dependent
family over M has two distinct labels in each fibre,
and an explicit bijective action between the two fibre
sets. The sum and product restrictions are generated by
the above structural formulas; identity uses a singleton
witness on equal endpoints. Gluing relabels the vertex
subpresheaf, with boundary labels 10 and 11. The test
enumerates all maps between dimensions 0..2, all base
points, sum/product elements, and composable restrictions.
The endpoint transport check additionally uses one fresh
coordinate (up to dimension 3), with all parameter maps
in the selected range and all base points. Constant-line
transport is checked to be identity. Both endpoint maps
of the loop are evaluated, and neither of the two possible
vertex bijections can intertwine its swap with identity.

Actual local Python execution with assertions enabled:

    396 bijections; 19872 composition checks; 792 evaluation checks
    76 boundary checks; 84 crossings; 274 transport squares
    nontrivial circle monodromy

Here bijections counts four type operations per selected
base restriction (M, sum, product and glue); composition
counts individual elements of those four operations.
The general universe obstruction is a proof, not an
exhaustive search of classifier candidates. This is
a restricted set-level regression, not a parser, higher
type checker or full universe implementation.

## 6. Research consequence

The trial condition answers XXXIX-K's transport problem
too aggressively: it guarantees a useful dependent
eliminator and structural closure but disallows a
universe capable of classifying even its own small
families. Do not adopt it as the foundational type
admissibility condition. Also do not treat the raw
equivalence-singleton contraction as a full proof of
univalence, even though it supports the restricted
eliminator above.

The next checkpoint should weaken the requirement from
invertibility of EVERY restriction to specified lifting
against a smaller class of relative inclusions. In
particular distinguish parameter-stable endpoint lifting
from coherent filling of compatible open boundaries and
from equivalence extension for the universe. Test the
Frobenius/closure obligation for dependent products:
pullback of the chosen lifting problems along admissible
families must have an appropriate lifting theorem, not
just pointwise transport. A universe candidate must
classify the admitted families with chosen structure
and support its own transport; nontrivial monodromy
is a mandatory regression. Compare with known algebraic
Kan and uniform fibration approaches before claiming
a noncubical alternative. No decision to identify
external observation axes with inner identity is made.
Native comparison realization remains unsolved.

## Verification

Exact preceding CI fully green. New script executed
locally, with its SHA-256 Git blob to be checked before
push. Combined-head CI and new Python lint pending.
No native declaration, axiom, proof hole or expected
test outcome changed.
