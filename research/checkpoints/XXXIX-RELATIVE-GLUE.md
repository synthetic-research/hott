# XXXIX-K — Relative gluing and the dependent elimination barrier

Same PR #8. The branch already contained XXXIX-J at 464cf696
when work began; continue from that exact head, not the older
XXXIX-I. The total-context interface and distinction between
bare and structured equivalence in XXXIX-J are retained.

## 1. Strict relative gluing on the actual observation category

Let C be our semicartesian observation category and Gamma a
Set-valued presheaf. A family A over Gamma is a presheaf on
its category of elements. Let i:Phi -> Gamma be a mono,
T a family over Phi, and e:T ~= i^*A a natural isomorphism.
Regard Phi as a subpresheaf, with at most one lift of each
generalized gamma. These are SET-valued families and strict
isomorphisms, not arbitrary homotopy equivalences.

Construct G=Glue(A,Phi,T,e) as follows at every generalized
gamma at stage n:

    G(gamma) = T(gamma) if gamma belongs to Phi(n),
               A(gamma) otherwise.
    u_gamma:G(gamma) -> A(gamma) = e_gamma on Phi, id otherwise.

For an arrow beta:m->n, define the actual restriction
    G(beta)_gamma = u_(gamma beta)^-1 A(beta)_gamma u_gamma.

This is a family. Identity and composition hold by cancellation.
On Phi, all restrictions remain inside Phi, and naturality of
e gives G(beta)=T(beta). The boundary reduction is literal
in this chosen presentation; u is a natural isomorphism
whose boundary is e. In particular, at a crossing from
outside Phi into Phi one MUST use e at the restricted
input. A naive restriction of the unglued value need not
even belong to the prescribed boundary type.

For any context substitution f:Delta->Gamma, the pulled-back
prescription uses Phi'=f^*Phi and e'=f^*e; membership and
the unique lifted point are exactly those at f(delta).
Thus the displayed formulas commute with arbitrary context
substitution (using the canonical split identification of
a mono with its image). This is not restricted to face
maps or representable contexts. It requires decidable
membership for an algorithm branching on Phi; the
semantic set construction does not assert decidability for
arbitrary monos. For representable face unions membership
is decidable by the earlier marked-axis calculus.

Introduction and elimination: given a section a of A and
partial section t of T satisfying e(t)=a|Phi, set
g_gamma=u_gamma^-1(a_gamma). It restricts to t. Conversely
unglue is u, and glue/unglue are inverse on these compatible
section data, by actual inverse cancellation. The glue
family is uniquely determined by these chosen fibre sets
and the requirement that u be natural. Multiple charts
must agree on their overlaps, not just have isomorphic
fibres there. This is a relative relabelling theorem;
no new homotopy or non-strict equivalence is obtained
by that theorem alone.

## 2. A generic equivalence-singleton line

Let A,B be families over Gamma and e:A~=B an isomorphism.
Let I=y_1 be the raw observation interval, with disjoint
endpoint subobjects 0,1. Over Gamma x I use the preceding
construction with base pr^*A, boundary union of both
endpoints, T=A at 0 and B at 1, and e_boundary=id at 0
and e^-1 at 1. This constructs G with

    G|0=A, G|1=B,
    u:G ~= pr^*A, u|0=id_A, u|1=e^-1.

Its inverse is a family of equivalences pr^*A~=G
restricting to id_A and e. Hence it gives a relative
line of pairs (G,u^-1) from (A,id) to (B,e) in the raw
presheaf of equivalence pairs, with strict endpoint and
substitution laws. This is dimension-uniform with respect
to EXTERNAL cube restriction. No connections, diagonals
or reversals of the cube category are used.

More explicitly, fix a global family A. Use the raw
set-valued presheaf universe whose n-codes are actual small
presheaves on C/n, and whose restriction is precomposition.
Let E_A(n) be pairs of a code B and a natural isomorphism
A restricted to C/n ~= B. The displayed operation gives a
natural map E_A x I -> E_A from the reflexive constant
map to id, using the compatible boundary data (with e
the generic equivalence). At a reflexive pair the entire
line is reflexive: both boundary types coincide with A
and u is identity everywhere. This is a contraction
in the RAW interval-line sense, with reflexive boundary
beta. It is not an assertion that E_A is contractible
for the inner Id of an independently constructed HoTT.
The universe of actual presheaf codes, not a quotient,
is essential to this distinction.

## 3. Exact obstruction to arbitrary dependent elimination

Even with this explicit line, allowing every raw
presheaf family as a dependent motive makes the proposed
equivalence induction rule FALSE.

The image of the reflexive section 1 -> E_A is a
subpresheaf. Its family P over E_A has singleton fibre
at the literal reflexive pair, empty fibre elsewhere.
It is a legal raw family: restriction of a reflexive
pair is reflexive, and from an empty fibre there is a
unique function to any target fibre. It has a
reflexive branch. But choose a code B distinct from
A and isomorphic to it, or B=A with a nonidentity
automorphism at stage zero. At that equivalence pair
P has empty fibre. A term of the proposed general
EqInd(P,d) would give an inhabitant of that empty set.

This counterexample does not rely on the raw interval
having non-equivalence paths. It applies even when
the specific glued line is made entirely of isomorphism
pairs and the endpoints satisfy all beta laws of
section 2. The motive itself is not transportable.

Independently, the raw I admits the family supported
on the endpoint 0: at a generalized alpha:m->1 it
is Unit if alpha is constant 0, Empty otherwise.
This is a presheaf by closure of that sieve. There
is no endpoint transport from Unit to Empty.
And a vertex-indexed product family on I can have
singleton at 0 and two-element set at 1. Thus raw
I-lines of type codes in general need not even
have equivalent endpoints.

Consequently a gluing construction, even one giving a
uniform raw line contraction of the equivalence singleton,
cannot prove computational equivalence induction unless
admissible motives have additional structure. The
obstruction is to the proposed rule in ALL raw
presheaf families, not to computational univalence
or relative gluing in a fibrant fragment. It also
does not follow that arbitrary motives should be
proof-irrelevant or that all observations must be
preserved by inner equivalences (see XXXIX-J).

## 4. What is required of a candidate local calculus?

For each admissible dependent type over E_A, we need
computational transport along the generic contraction
line, natural in the generalized equivalence input,
with reflexive computation. Closure under substitution
alone does not imply this, as the counterexample
is substitution-stable. Nor is it enough to make
unglue an isomorphism.

One can formulate the required rule by supplying an
operation on a family P over Gamma x E_A that extends
the reflexive branch along the specified contraction
line. If such an operation is assumed for every P,
it is just the equivalence-induction obligation of
XXXIX-J in another form; it is not a derivation of
univalence. The productive next step is to define
a restricted grammar of transportable families, derive
its closure under Pi/Sigma/Id and verify closure of
the universe itself under gluing. For arbitrary higher
types e is a homotopy equivalence, not a strict
bijection: the current cancellation proof is no
longer a strict construction and coherent relative
extension must be generated, not assumed.

The known cubical glue construction is a relevant
benchmark. Cohen--Coquand--Huber--Mörtberg couple
gluing with composition/fibrancy and use it in the
construction of universe composition and univalence;
Cartesian cubical theories also use equivalence
extension with Kan operations. The present experiment
does NOT adopt that inner syntax, nor supply a new
alternative to Kan composition. It identifies a
specific missing operation on our existing observation
index. We should investigate a local syntax whose
transport/filling rules can be checked and generated
without circularly postulating the entire desired
equivalence induction. Simply interpreting raw
observation axes as inner paths has now failed.

## 5. Executable calibration

relative_glue.py uses representable y_2, boundary union
x0=0 or x1=1, and vertex-product bit families, with
prescribed relabelled boundary sets whose labels depend
on the actual root vertex. The chosen relabelling
permutes the two labels according to vertex parity.
On a crossing the decoder, restriction and new
encoder implement the displayed conjugation.
All residual substitutions between dimensions 0..2
and all bit sections at those stages are enumerated.
The rebasing count checks the same composite index
formula under the pulled-back prescription; it is
not a separate arbitrary-presheaf implementation.
Two charts are merged at their three covered vertices;
a swap mutation in the overlap is rejected. This
vertex chart test is specific to the selected product
family, not a general algorithm for descent of
arbitrary natural transformations.

The line calibration uses y_1, a bit family A and
the relabelled family B with labels 2,3 and e(b)=3-b.
Its unglue/relative restriction laws and strict endpoint
restrictions are checked. The sieve closure test
covers all maps with source and target dimensions
0..2. The general counterexample to equivalence
induction is the proof in section 3, not an implemented
general code classifier or dependent type checker.

Actual local Python execution with assertions enabled:
    264 identities; 105040 composition; 105040 rebasing checks
    3110 boundary restrictions; 1080 crossings; 137 sieve checks
    1784 glued equivalence-line restrictions
    overlap mutation rejected; raw interval admits nontransportable motives

The formulas in sections 1--3 are independent of the
finite enumeration. No claim of higher univalence,
native realization or general normalization. No native
declaration, axiom, hole or manifest expectation changed.

References:
- Cohen, Coquand, Huber, Mörtberg, Cubical Type Theory:
  a constructive interpretation of the univalence axiom,
  https://arxiv.org/abs/1611.02108 (glue and composition).
- Angiuli et al., Syntax and models of Cartesian cubical
  type theory,
  https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/syntax-and-models-of-cartesian-cubical-type-theory/01B9E98DF997F0861E4BA13A34B72A7D
  (equivalence extension and Kan operations).

## Verification

Exact preceding run 47669839937 at 464cf696 passed
191/191 pinned Narya outcomes and 0/180 Narya layout
violations. Its two Ruff layout hunks in presentation_paths.py
are applied exactly. The new relative_glue.py was executed
locally, and exact committed SHA-256 Git blob verification
is required before push. New Python lint and combined-head
CI remain pending.
