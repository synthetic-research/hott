# XXXVII-N — Stratified type-code universe for the marked model

## Scope and a necessary correction

The present Narya documentation explicitly states that the single
universe Type contains itself and that this makes the type theory
inconsistent. Universe levels are planned. See Built-in types,
https://narya.readthedocs.io/en/latest/built-in-types.html.
Consequently a consistent set-valued presheaf model of unrestricted
current Narya is not the research target. The compiler accepts
unstratified syntax; compiler acceptance is not evidence that a
particular proof has a consistent interpretation.

This note supplies a universe for a proposed LEVEL-STRATIFIED
interpretation of the marked-axis signatures, not a model of
Type:Type. The level assignments below concern inspected declarations
and do not amount to elaboration of all accepted source at explicit
levels. Positivity, productivity, normalization, and the complete
syntax-to-model theorem remain distinct tasks.

The construction uses the standard Hofmann–Streicher presheaf
universe (see Awodey, *On Hofmann–Streicher universes*,
https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/on-hofmannstreicher-universes/97FD8FFB986B0336F9E1072427284B13).
The specific marked-axis size and relation-code calculations below
are our application of that construction. For the ambient internal
parametricity setting see Altenkirch, Chamoun, Kaposi and Shulman,
*Internal parametricity, without an interval*, arXiv:2307.06448.
Do not attribute the proposed native higher-codata interpretation
to either reference.

## 1. Codes, decoding and substitution

Fix a countable binary semicartesian cube category C and a
metatheoretic hierarchy of Grothendieck universes V_i = V_(kappa_i)
for strictly increasing strongly inaccessible cardinals kappa_i,
all containing the data of C. Work in an ambient larger universe.
This is an explicit relative set-theoretic assumption, not a claim
to derive inaccessible cardinals internally. Write Set_i for sets
belonging to V_i. Use chosen actual sets and restriction functions,
not isomorphism classes of presheaves.

Define the code presheaf U_i and its total decoding El_i by
  U_i(n) = Fun((C/n)^op, Set_i)
  El_i(n) = { (A,a) | A in U_i(n), a in A(id_n) }.
For alpha:m->n, let alpha_*:C/m->C/n postcompose by alpha.
Then
  U_i(alpha)(A) = A o (alpha_*)^op,
  El_i(alpha)(A,a) = (U_i(alpha)A, A(id_n -> alpha)(a)),
where the second expression denotes the contravariant restriction
along the arrow alpha -> id_n of C/n. Projection forgets a.
The identity and composition equations follow from functoriality,
with strict chosen reindexing by precomposition.

A dependent family F over Gamma with stage fibres F(n,gamma)
in Set_i has a classifying map chi_F:Gamma->U_i:
  chi_F(n,gamma)(alpha:m->n) = F(m,Gamma(alpha)(gamma)).
On arrows use the given restriction functions of F.
Decoding at id_n recovers exactly F(n,gamma).
Conversely a natural A:Gamma->U_i gives these stage fibres,
with restrictions supplied by A and the code's action on slice
arrows. These constructions are inverse for the chosen
dependent-family presentation; arbitrary small maps are classified
up to their chosen fibre presentation. This is the split
dependent-presheaf version of the small-map classifier, not a
claim that arbitrary set-theoretic pullback squares are literal
equalities. Reindexing F by a context map reindexes chi_F by
composition, as required for a substitution-stable universe.

There are inclusions U_i -> U_(i+1) preserving decoded sets.
The presheaf U_i itself is small at level i+1, and is classified
there by applying chi to the constant-over-terminal family.
It is NOT small at level i: already U_i(0) contains distinct
constant codes for every ordinal below kappa_i. Thus it has at
least kappa_i elements. In particular this construction cannot
interpret the unstratified rule Type:Type by pretending the
same code is small at its own level. This is an obstruction
to THIS universe construction independently of the known
inconsistency of the unrestricted syntax.

## 2. Higher codes and their actual instantiation

The following calculation explains why a marked higher code
is not just an isomorphism between its endpoint codes.

Let A in U_i(n+1), with face codes A_0,A_1 in U_i(n) given by
the two embeddings delta_e:n->n+1 fixing the last coordinate.
For alpha:m->n and a_e in A_e(alpha), define
  R_A(alpha,a_0,a_1) =
    { x in A(D alpha) |
      A(delta_0^m)(x)=a_0 and A(delta_1^m)(x)=a_1 }.
Here D alpha:m+1->n+1 extends alpha by the last variable;
the restrictions refer to the arrows alpha followed by
delta_e^n -> D alpha in the slice, induced by delta_e^m.
This is a small dependent presheaf over the presheaf of
generalized triples (alpha,a_0,a_1), since a substitution
beta:l->m commutes with D and both faces. It is the decoded
relative bridge family of A with specified endpoints.
In particular it retains the interior code over every
generalized input and does not identify two types merely
because their endpoints agree.

Conversely, given A_0,A_1 and such a small family R, build
a code on C/(n+1). For a map f:m->n+1:
- If its last output is the constant e, factor f=delta_e^n beta
  and use A_e(beta).
- If its last output is variable j, uniquely permute that input
  into the last position and delete it and the last output.
  The remaining substitution beta:m-1->n is semicartesian.
  Use the dependent sum of R(beta,a_0,a_1) over the two
  endpoint inputs a_0,a_1.
The first case uses the original endpoint code literally.
For precomposition, if the marked variable survives, restrict
the endpoint inputs and R via the induced unmarked substitution;
if it becomes a constant, project the appropriate endpoint
and restrict it by the induced unmarked substitution. In the
constant case restrict A_e as usual. The uniqueness of these
factorisations and functoriality of R and A_e give the identity
and composition laws. No variable may be duplicated, which
is precisely the semicartesian assumption. This constructs a
small code with the given face codes, and its relative fibre
is canonically isomorphic to R, by packaging/unpackaging
the fixed endpoint inputs. For an original A, reconstructing
from R_A gives an isomorphic family over the representable,
not necessarily the same code in U_i(n+1). These operations
are natural in the generalized parameters; the isomorphism
does not assert judgemental eta of higher type codes.

This is the external relation-code construction behind the
Gel example (see Narya Parametricity documentation,
https://narya.readthedocs.io/en/latest/parametricity.html,
and the actual Gel in fibrancy/obstructions/root_eta.ny).
The implementation restricts the introduction of such codes
to canonical record/codata syntax. We have not interpreted
every such native code declaration or all of its conversion
rules. In particular the universe is a universe of actual
presheaf data rather than isomorphism classes. A model need
not distinguish every pair of nonconvertible expressions;
negative rfl probes are NOT semantic inequalities. It must
distinguish the codes separated by accepted Empty-valued
discriminators. Unit versus the empty relative Gel is
distinguished by its decoded fibre, so the Root/Joint
semantic obstruction is compatible with this universe.
No claim that all anonymous canonical declarations are
distinct in this extensional model is required for soundness.

## 3. Smallness of the marked functors and their final coalgebras

For an arbitrary (possibly large) base presheaf S, call a family
i-small when every fibre over every generalized base element
is in Set_i. A large base does not itself make its fibres large.
The construction of XXXVII-H/I/K operates on E/S.

Pullback preserves i-small families. A dependent product Pi_q
preserves them if q has i-small fibres. Indeed over a fixed
representable generalized base element, the compatible sections
are a subset of a product indexed by the slice's arrows and
the generalized input elements above them. The slice is
countable and each input fibre is small; by inaccessibility the
index set, product and compatibility subset are small. Use
the split dependent-family presentation so the chosen value
is a member of V_i. Finite sums/products, diagonal equality,
and countable inverse limits of i-small fibres are i-small.
The latter follows from closure under countable products
and subsets, with the equalities enforcing compatibility.

The marked right adjoint j_* preserves i-small families even
when S is large: the exact pointwise formula of section 7 of
XXXVII-MARKED-AXIS-COALGEBRA.md expresses its fibre at (n,s)
as a finite product of i-small factors, not a product
indexed over the whole large category of elements of S.
This avoids a potentially serious size error in an arbitrary
right Kan extension argument. The local terms L and child
input projection q of H are i-small for the K and Q
signatures when A,B are level-i codes. Thus
  H(X) = j_*(L x Pi_q c^*X)
preserves i-small families over its fixed base S. The terminal
family is i-small, so every finite term of the final sequence
and its inverse omega-limit are i-small. The previously
established preservation of the limit gives the coalgebra
structure in the large ambient category, and the resulting
family can be classified by U_i. This also works with a
large extra parameter N:BridgeEquivInterface_i in the
base, provided its output equivalences have small endpoints.
No product over all possible N is used inside a fibre.

For fixed small A and B, the semantic fibrancy object K(A)
and comparison object Q(A,B,e,Af,Bf) are small. Dependent
sums defining ForwardFibre and BackwardFibre are then small.
Their combined local tuples are small; if the checked
contractions are interpreted, they are terminal in the
respective input slices. Consequently the conditional
terminality argument of section 5 applies with a universe
bound, rather than relying on unspecified large final
coalgebras being small. This is closure of the particular
marked functors of the external interpretation; not a
closure theorem for unrestricted native codata declarations.

## 4. Initial declaration-level level audit

Use schematic cumulative levels. Br, dependent products and
sums, equality and Eqv preserve the maximum levels of their
decoded input types; a quantifier over U_i uses level i+1.
The following assignments are upper bounds and describe
a possible level-polymorphic reformulation, not a checked
level elaboration. For definitions where the compiler's
universe erasure hides different instantiations, insert
level arguments separately at different occurrences.

Sources at the current checkpoint:
- foundations/outer_fragment.ny: eq_i(A,a,b) in U_i;
  dependent_equality.ny: outer.ap and outer.tr polymorphic
  in independent source and motive levels. In particular
  transport in a universe of codes can have a source in
  U_(i+1) and motive fibres in U_i.
- foundations/contraction.ny and bridge_equivalence.ny:
  Pair, Contr, Eqv and graph conversion at max of their
  argument levels. Quantifying over all small type codes
  in the signature is one level up.
- foundations/fibrancy_transfer.ny: isFibrant_i(A) and
  FibrancyComparison_i(A,B,e,Af,Bf) in U_i for A,B in U_i;
  child relative types stay in U_i. BridgeEquivInterface_i,
  quantified over A0,A1,B0,B1 and higher codes, is in U_(i+1).
  The parameter N does not force the comparison *fibre*
  to that level. Its family signature is large.
- comparison/forward.ny and backward.ny: ForwardState_i
  and BackwardState_i contain A,B:U_i, hence live in
  U_(i+1). ForwardFibre_i and BackwardFibre_i at a given
  state are in U_i. Boundary bases with state parameters
  remain in U_(i+1); prescribed relative fibres stay small.
- boundary/uniform_selection.ny and boundary_tower.ny:
  Family_j has fields base:U_j and fibre:base->U_j;
  Family_j itself belongs to U_(j+1). A comparison family
  can use Family_(i+1) with cumulativity (or a two-level
  base/fibre variant). The internal dimension recursion
  boundary_n preserves j, since BoundaryBase adds only
  fixed cells and witnesses, not a universe quantifier.
  TowerBase and TowerFibre need no universe increase
  with n. Dim is a small natural-number type.
- boundary/closed_lift_presentation.ny: S:U_j,
  T:S->U_k, X:U_k (or common upper level) and m of
  ClosedLiftPresentation. Its fields contain S.0 and
  Eqv of decoded relative types, so m's type is in
  U_max(j,k). The child transition passes S.0,T.0,m.0
  and the composed decoded equivalence at the same
  levels. For the tower application S may be larger
  than the actual decoded fibres. Separate levels or
  cumulativity suffice at this schematic signature.
- comparison/unital_successor.ny: specialised unit laws
  quantify over boundary states in U_(i+1); the equations
  themselves compare small native fibres. Both the
  premise and arbitrary-dimensional conclusions are
  naturally large propositions, not members of U_i
  simply because their instances are small.
- obstructions/root_eta.ny: Root_i has a .root.p field
  returning the CODE presheaf U_i, not an arbitrary
  decoded small type. Thus Root_i is in U_(i+1), and
  Edge and Square over Root_i stay there. The equality
  used to discriminate codes is at the larger level;
  the transport motive is small. Gel's decoded relative
  fibres may still be in U_i. This is a critical use of
  distinct universe levels, not evidence of Type:Type.

This audit is intentionally not a claim that all actual call
sites, recursive definitions, or the full 180-case suite
can be assigned these levels. In particular definitions
whose state has a type-valued family, polymorphic functions
passed as values, self instantiations of generic representations,
and the universe fibrancy/univalence target require a
whole dependency-closure audit. A future level checker must
distinguish a type's decoded level from the level of its
type-code term and the level of the function quantifying
over its code. Conflating these produces spurious cycles
or hides genuine ones.

## 5. Consequence and next research test

The universe obstacle for the proposed K/Q *external signature
model* now has a concrete size-bounded solution, conditional
on stratification and the identified signature interpretation.
The terminality theorem is meaningful for small types in
this hierarchy. It is not a model of the current unrestricted
single-universe Narya, a validation of all checked proofs,
or a derivation of universe fibrancy. U_i is an outer code
classifier. The prospective inner fibrant universe consists
of a small code WITH its fibrancy data and is a different
object; its own higher fibrancy/univalence is the next
mathematical problem only after the comparison result is
justified.

Next: produce a mechanically checkable level assignment for
the dependency closure of the unit-to-bisimulation theorem
and the actual local contraction lemmas. If the unstratified
source cannot be stratified as written, identify the exact
constraint cycle and reformulate it with levels; do not
silently replace Type:Type by a consistent axiom. Separately
study whether a computational outer equality coinduction
principle can be restricted to these small terminal-valued
comparison signatures. A semantic terminality proof in an
extensional model alone does not provide computation rules,
and cannot establish syntactic derivability or independence.
