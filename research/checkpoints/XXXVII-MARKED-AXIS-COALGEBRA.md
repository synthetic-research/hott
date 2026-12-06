# XXXVII-H — Marked-axis coalgebra semantics

Status: external categorical construction for the indicated signatures,
conditional identification with the native fragment. Not a compiler
verified model, not an independence or normalisation theorem.

## 1. Ambient category and marked context

Let C be the binary semicartesian cube category (substitutions of
variables by constants or distinct variables, with permutations);
write E = Set^(C^op). Use a larger ambient universe for the categories
of elements and Kan extensions. The size of the universe classifier
and closure of the chosen small universe are separate obligations.
Interpret outer eq, at this stage, by diagonal equality in E,
not by a cubical path type.

For a base presheaf S, write E_S = E/S, equivalently presheaves on
el(S). Let D:C->C add a distinguished last coordinate and send a
substitution alpha to alpha+id_1. Let M_S = S o D^op, the presheaf
of marked base cells. Write
  j: el(M_S) -> el(S), (c,s) |-> (D c,s).
On arrows j acts by D. Its pullback on presheaves j^* is
precomposition; j_* = Ran_(j^op) is its right adjoint. This is not
a claim that the context-shift operation is internally definable
in Narya. It is external category theory.

For X in E_S, j^*X(c,s) is the WHOLE X-cell over the marked base
cell s, with no endpoint chosen afresh. A natural map out of
j^*X specifies a field in a context with one distinguished
coordinate. Its values at every unmarked context c, including
every generalized input, are part of the map. Symmetry gives
the field along any chosen coordinate; naturality under
alpha+id_1 gives compatibility in the other coordinates.
Substitutions deleting the marked axis are not in this
marked-arrow category: the field has no projection along a
missing axis. Degenerate marked cells are still objects
of el(M_S), not removed. The assignment does NOT assert a
new prescribed computation along a degeneracy of the marked
axis. Whether native syntax imposes extra equations there,
and how the interpretation handles those equations, must
be checked separately.

## 2. A concrete class of functors

Over M_S take input presheaves I_R, I_L, I_C with projections
q_R,q_L,q_C to M_S (equivalently projections of their element
categories). Take local tuple families T_R over I_R and T_L
over I_L, and a child-base map c:I_C->S. Here c maps a cell
at unmarked dimension d to a state at dimension d, not d+1.
In element categories it sends (d,input) to (d,c(input)).
Write Pi_q for dependent product, equivalently the right Kan
extension of a family along the input projection.

Define on E_S:
  L = Pi_(q_R) T_R x Pi_(q_L) T_L  (over M_S)
  R(X) = Pi_(q_C) c^* X            (over M_S)
  H(X) = j_* (L x R(X)).

All products are in the appropriate slice. On morphisms,
H acts by c^*, Pi_(q_C), product with the identity of L, and j_*.
By the adjunction, a coalgebra X -> H(X) is exactly a natural
map j^*X -> L x R(X). By dependent-product adjunction this is
equivalently:
- for each marked X-cell and each compatible right/left input,
  a complete local tuple (not independently selected code);
- for each marked X-cell and compatible child input,
  a child X-cell over c(input).
The tuple types and child-base map depend on the fixed S-cell
and input, not on the marked X-cell. Morphisms of coalgebras
are exactly the maps over S commuting with these operations.
This specifies a genuine external category of structured
presheaves; no appeal to induction on cube dimension.

Since c^*, Pi and j_* preserve limits, H preserves limits
of nonempty connected diagrams: product with fixed L does
so (the limit of a nonempty connected constant L-diagram
is L). In particular H preserves limits of inverse omega
chains. Thus it has a final coalgebra: start from 1 in E_S
and form the final sequence 1 <- H1 <- H^2 1 <- ... .
Its limit Z has an isomorphism Z -> H Z because applying H
commutes with the limit and the shifted sequence is cofinal
for limits. Every coalgebra has a unique compatible cone
into this sequence, obtained by successive applications of
its structure map; this gives its unique map into Z, which
is a coalgebra morphism by the same limit equations.
This argument concerns the external large category; it
does not prove small-universe closure.

If T_R and T_L are terminal in their respective slices, L
is terminal, and H preserves the terminal object. In this
case the final coalgebra is already 1, without the omega
construction. This establishes terminality of the proposed
signature, not yet of a native type.

## 3. Instantiate the two native signatures separately

Source: fibrancy/foundations/fibrancy_transfer.ny, definitions
isFibrant and FibrancyComparisonWithBridgeEquiv (with N fixed
to bridge_equiv for the latter's concrete instance).

First, take S to be the type classifier (universe of small
presheaf families, with suitable size). In a marked cell
A2 over A0,A1, take input families A0 and A1 respectively.
The two local tuple families are
  T_R(a0) = Sigma(a1:A1). A2(a0,a1),
  T_L(a1) = Sigma(a0:A0). A2(a0,a1).
The child input is (a0,a1), and c sends it to A2(a0,a1).
These data define H_F by section 2. Its local families
need not be terminal; finality follows by the omega
construction in the ambient category. This is a candidate
interpretation of the five methods of isFibrant.

Second, given that interpretation K of isFibrant, take
S = (A,B,e,Af,Bf) with Af:K(A), Bf:K(B), e an outer Eqv.
In a marked context, the right and left input families
are A0 and A1, respectively. The right local tuple is the
pair of eq and eqd codes relating the actual source
transport/lift, mapped through e, to the actual target
transport/lift at e.to(a0). Left is analogous. These local
types are determined by the base state (including Af,Bf),
not by the comparison witness. The child input is (b0,b1)
in B0 x B1, and c sends it to
  (A2(e0.fro b0,e1.fro b1), B2(b0,b1),
   bridge_equiv(...,b0,b1),
   Af2.id(e0.fro b0,e1.fro b1), Bf2.id(b0,b1)).
With an abstract N, include it in S and use its actual
child operation, just as in the native declaration.
This defines H_Q, again with a final coalgebra Q by
section 2. No need to assume its local code types are
terminal for arbitrary Af,Bf (they may be empty).

These are two successive final coalgebras, not a circular
definition of K and Q. The interpretation of the outer
type constructors, Eqv, universe and bridge_equiv on
which the construction depends is assumed here. The
existence of final objects for the indicated functors
does not check the rest of the language.

## 4. Combined comparison functors

Now fix a forward state S_+=(A,B,e,Af) or backward
state S_-=(A,B,e,Bf). Let the proposed total comparison
objects C_+ and C_- be the dependent sums in
ForwardFibre and BackwardFibre, interpreted using K,Q.

Use the following data over M_(S_±):
- T_R, T_L are the complete local transport/lift/code
  tuples of forward_right_spec, forward_left_spec or
  backward_right_spec, backward_left_spec at an actual
  source input. The unknown fibrancy transport/lift and
  its comparison code are one dependent tuple.
- Forward child input: (b0,b1) in B0 x B1. The child
  state is forward_child_state (with Af2.id); the output
  is the pair of target fibrancy child and comparison
  child, at that same state.
- Backward child input: BackwardChoice, namely (a,b,p0,p1)
  with p_i:e_i.fro(b_i)=a_i. The child state is
  backward_choice_child (with Bf2.id); the output is
  backward_choice_value. This parameter keeps the
  source-indexed fibrancy child and target-indexed
  comparison child aligned.

These formulas are the base/input part of the existing
checked child maps in fresh_child_uniform.ny and
backward_cross_child.ny. In this diagonal outer-equality
model, e is an isomorphism of input presheaves, with inverse
e.fro. Consequently a section of the complete forward
local tuple family is EXACTLY the original pair of
target-indexed observation and source-indexed code:
precompose the observation with e.to to pack, recover
it with e.fro to unpack. The dependent code is transported
along the inverse laws, which are literal equalities in
this model. The backward local tuple uses the same source
input for both fields. The map BackwardChoice -> B0 x B1
is an isomorphism (each inverse-image a and diagonal
path is uniquely determined); its projection to A0 x A1
is also an isomorphism by e. Thus the combined backward
child section is exactly a source-indexed first child
and a target-indexed code child with the prescribed
dependency, not two independently chosen outputs.
All these claims are natural in the unmarked context
because they use maps and inverses in the presheaf slices.

The four complete tuple families are terminal in their
input slices: their checked outer contractions
(SectionSpec.c) interpret as a section and diagonal
equality from each element to its centre. Equivalently
their component sets are singletons at every generalized
input. This uses validity of the local contraction
lemmas in the ambient interpretation. Therefore the
combined H_+ and H_- of section 2 preserve terminal objects.
Their final coalgebras are terminal.

## 5. Why the dependent total is final, under the stated interpretation

There is a more precise bridge than simply assuming that
the sum of two final coalgebras is final.

For any combined coalgebra X over S_+, forget the comparison
code from its local tuples; unpack child data as above.
Regarding X as an object over the unknown type B yields
an H_F-coalgebra: the actual target-indexed transport/lift
and child transition. By finality of K there is a unique
operation-preserving map X -> K over B. Together with its
original state, this determines a map X -> (A,B,e,Af,Bf)
with Bf equal to that interpretation of the unknown
fibrancy. The remaining codes and child transitions now
make X a coalgebra for H_Q over this expanded state:
the first map's coalgebra-morphism equations are precisely
what identifies its child Bf with Bf2.id at the chosen
inputs. Hence finality of Q gives a unique compatible map
X -> Q over the expanded state, i.e. X -> C_+ over S_+.
Both maps commute with all marked operations. Conversely
the projections and local packing of C_+ provide its own
combined coalgebra structure. Any combined morphism to C_+
must first be the unique K-map after forgetting the code,
then the unique Q-map over the expanded state. Therefore
C_+ is final for H_+.

The backward proof forgets the code to obtain a K-coalgebra
over A instead. The child is recovered at each actual
A input by the natural inverse of the BackwardChoice
projection; the Q-code is recovered at each B input by
the other projection. The K-morphism child equation is
used at the aligned source input, not a fresh unrelated
choice. The same two applications of finality prove C_-
final for H_-. More generally these forgetful constructions
use the map between base slices induced by the projection
to A or B; an object over the larger base is an object
over the smaller base by composition, and naturality of
the child-base square gives the coalgebra on that object.
No preservation of finality by an arbitrary dependent
sum is asserted.

This is an external categorical proof for the proposed
marked-operation semantics. In that semantics C_± are
terminal over S_±, so every full boundary fibre is
a singleton, the actual replacement units hold, and
all-dimensional comparison filling holds. Any natural
endomorphism over S_± is the identity. This gives a
candidate positive semantic explanation of the original
unit, rather than a separation model.

## 6. Remaining obligations and falsification tests

The construction interprets the two signatures as ordinary
coalgebras on marked-context presheaves and proves their
external finality/terminality there. The key unproved
identification is that these coalgebra operations and
morphisms give exactly the intended native semantics,
including substitution of arbitrary cube terms, the
compiler's higher comatches and their beta rules,
constraints on marked-axis degeneracies (if any),
and permissible corecursion. A proof of semantics for
the full nonmodal fragment, including the universe,
indexed data, outer eq elimination and accepted recursive
definitions, is not supplied by this note. A model of
just these abstract signatures is not an independent
consistency proof of all the checked source. Nor does
it prove any judgmental equality or give an internal
computational equality coinduction rule.

The Root/Joint counterexamples are compatible with the
construction: their local root field takes values in a
universe, not a terminal tuple family. A Root signature
has H(X)=j_*U (a constant endofunctor), so its final
coalgebra is j_*U, not 1. Restricting to the visible
ordinary field loses higher components of the Kan
extension. This provides a concrete sanity check; one
must still interpret the exact Root/Gel witnesses in
the complete model before claiming a validated model
of their proofs.

A strong next step is to check the marked-axis semantics
against actual upstream rules, rather than treat
finality as an axiom of the implementation. In particular
check the relation between the universe of higher
codata comatches and j_*, and the computation of a
field under sym and substitution along a marked-axis
degeneracy. If the proposed model fails, identify that
specific rule. If it succeeds, semantic thinness still
does not imply syntactic derivability: the final
coalgebra semantics may validate equations between
nonconvertible terms. Computational equality and
independence require additional work.

## References and scope

- Narya, Higher datatypes and codatatypes:
  https://narya.readthedocs.io/en/latest/higher-types.html
  describes one-dimensional fields, axis-indexed instances,
  symmetry, and the context shift for higher copatterns.
- Narya, HOTT inside parametricity:
  https://narya.readthedocs.io/en/latest/hott.html#hott-inside-parametricity
  gives the five-field fibrancy signature.
- Narya, Parametricity:
  https://narya.readthedocs.io/en/latest/parametricity.html
  identifies semicartesian cubical sets as a semantic setting.
- Altenkirch, Chamoun, Kaposi, Shulman, Internal parametricity,
  without an interval, https://arxiv.org/abs/2307.06448,
  establishes a presheaf model for that theory.
- Kolomatskaia, Shulman, Displayed type theory and
  semi-simplicial types, https://arxiv.org/abs/2311.18781,
  is a relevant but distinct theory of displayed coinduction.

The marked-context endofunctor and the two-stage finality
argument here are a proposed construction in this research,
not results attributed to these references.

## 7. XXXVII-I: exact pointwise form of the marked right adjoint

This section supplies the missing calculation of the Kan extension
at a generalized element. It concerns one marked axis, precisely
the intrinsic dimension of every field in K and Q. It does not
replace the right Kan extension by a product of only the ordinarily
projectable fields.

Use cube objects n with coordinates 1,...,n. A substitution
alpha:m->n is an n-tuple whose entries are 0,1 or variables in
[m], with no variable repeated. To avoid ambiguity, the constants
0 and 1 are distinguished from variable indices. Composition is
substitution. D m=m+1 with last coordinate marked. Let
pi_n:D n->n forget the marked coordinate. For 1<=i<=n let
sigma_i:D(n-1)->n be the permutation placing the last coordinate
in position i, preserving the order of the other coordinates.

For s in S(n), write y_(n,s) for the representable on el(S).
At (m,t) in el(M_S), the restriction j^*y_(n,s) has elements
alpha:D m->n with S(alpha)(s)=t. Exactly one of these disjoint
cases occurs:

* The last input variable is unused in alpha. Then alpha
  = beta pi_m = pi_n D(beta) for a unique beta:m->n.
  By the base condition this is a map of marked contexts to
  (n,S(pi_n)s).
* The last input variable occurs in precisely one output
  position i. Remove that entry to obtain the unique
  beta:m->n-1, so alpha=sigma_i D(beta). The base condition
  gives a map of marked contexts to (n-1,S(sigma_i)s).

The fact that a variable occurs at most once is essential;
the formula need not hold for cube categories with diagonals
or connections. Precomposing by D(gamma) preserves which case
occurs (the marked variable is fixed and unmarked substitutions
cannot introduce it elsewhere), and composes the corresponding
beta. Thus the factorisation is natural in (m,t). It yields the
actual coproduct of representables
  j^* y_(n,s) =
    y_(n,S(pi_n)s) + sum_(i=1)^n y_(n-1,S(sigma_i)s)
in the marked slice's category of presheaves.
By adjunction and Yoneda,
  (j_*Y)(n,s) =
    Y(n,S(pi_n)s) x product_(i=1)^n Y(n-1,S(sigma_i)s).
All equalities here mean canonical external isomorphisms.
The first factor is the fresh field at the degenerate marked
extension of s; the remaining n factors are the present fields.
A zero-dimensional generalized element has no projectable
ordinary field but DOES have fresh data. There is no hidden
extra arbitrary assignment on nonrepresentable contexts:
Yoneda plus naturality determines it.

### Restriction under every cube substitution

For alpha:m->n and s'=S(alpha)s, let a cell at (n,s) be
(y_*,y_1,...,y_n) in the displayed product. Its restriction
to (m,s') is determined as follows (Y acts contravariantly
along the specified maps of marked contexts):
- Fresh component: restrict y_* along alpha, using
  alpha pi_m=pi_n D(alpha).
- Present component i of the m-cell: if alpha uses input
  variable i in output j, remove that output and input to
  obtain beta:m-1->n-1. The square
  alpha sigma_i = sigma_j D(beta) proves that this component
  is Y(beta)(y_j).
- If alpha does not use input variable i, delete the unused
  input to obtain beta:m-1->n. Now
  alpha sigma_i = pi_n D(beta); the component is
  Y(beta)(y_*), a restriction of the fresh field.

The last case is the marked-axis degeneration law of this
model: the new present field on a degenerate axis is obtained
from fresh data, NOT by degenerating an unrelated present
field. Identities and composition follow from uniqueness of
the factorisations of the original cube maps, or directly
from functoriality of the right Kan extension. Constants
and permutations are included in alpha, not assumed away.
For a permutation, each present factor is permuted and
restricted in its remaining coordinates. In particular,
one must not simply permute numerical labels without the
induced unmarked symmetry.

At a prescribed relative boundary, these same formulas
specify the face constraints on the n+1 factors. For a
face fixing an old axis i, the corresponding present field
disappears from that face; the other present fields restrict
by the appropriate face map, as does the fresh field.
For an object interpreted as a fixed point X=j_*Y(X),
the isomorphism transfers the formulas to its coalgebra
fields. In the simultaneous signatures the field family
Y(X) consists of the complete dependent local tuple sections
and child sections; their restriction maps are those of
the dependent products, not arbitrary coordinatewise
assignments. No claim of independence of individual
dependent proof codes is needed.

### Native comparison with the calculation

Narya's documentation, Higher datatypes and codatatypes
(https://narya.readthedocs.io/en/latest/higher-types.html),
describes n ordinary projections for a one-dimensional field
and an additional higher comatch clause; at a higher comatch
the parameter context is itself extended by the field
dimension. This matches the n+1 factors exactly, including
the fresh factor not visible by ordinary projection. The
documented symmetry reduction is also the expected
permutation law. This is evidence for the proposed
interpretation, not a formal substitution theorem.

The new expected-accept Narya module
fibrancy/obstructions/marked_axis_probes.ny uses the actual
Root signature. Define root_fresh_value x = (rel x).root;
its higher action on an Edge is edge_fresh_value. An Edge
with Unit in the present field and the empty Gel in its
fresh field tests that the two components do not become
identified by a marked degeneration. The generic probes
predict that the old present axis of rel x is the
degeneration of RootCode x, the new present axis is
edge_fresh_value x, and a symmetry exchanges the positions.
The final probes evaluate the two existing fresh_good/bad
squares via the fresh observer's higher action, then
transport into the empty Gel to discriminate them. This
is a concrete prediction of the unused-variable case of
the Yoneda splitting. It is distinct from the earlier
Root/Joint ordinary observer collision. Compiler acceptance
of these exact equations is pending; if the orientation
or type of a probe differs, inspect the native rules before
changing the expected statement.

### What is still missing

The pointwise formula and restriction laws are proved for
the external marked-context construction itself. They
address the earlier abstract Kan-extension/substitution gap:
the candidate model now has an explicit interpretation of
the extra field and of an axis being deleted. They do not
prove that every native dependent comatch, arbitrary term
substitution, recursive definition, universe and indexed
datatype is interpreted correctly. In particular, native
self-dependent field types must be represented by the
actual dependent tuple and child data; the calculation
for a presheaf Y does not by itself validate that
translation. Corecursion, universe closure and outer
equality elimination remain separate obligations.

Thus this is a concrete extension of XXXVII-H's proposed
model, not an unconditional consistency result, an outer
eta axiom, or a proof of the specialised units in Narya.

## 8. XXXVII-J: distinguish semantic equations from conversion

Run 47641106959 rejected the named-square fresh computation:
the result is a neutral permuted projection of fresh_bad.
An attempted transport through the SquareFreshType alias
also triggered an internal compiler anomaly. These are
not counterexamples to the external Kan extension theorem.
The exact named conversion is retained as a separate
pinned-revision regression; the transport is not assumed
or counted as an accepted theorem. The generic square
degeneration equation and explicit Edge discriminator are
candidate positive probes. The status of section 7's
claimed square discriminator is therefore open.

The new dependent-field probes use the actual forward and
backward signatures, rather than just the nondependent
Root signature. Their complete local tuple evaluations
use the actual dependent code at the actual image input,
and the child evaluations include both first and code
components. They test the equality of the higher action
of an evaluator and the direct projection on the new
marked axis after degenerating a supplied native bridge.
The reverse child probe uses the canonical inverse
parameter; arbitrary inverse-image choices require the
previously checked alignment machinery. These tests cover
a specific substitution family, not arbitrary substitutions
or dependent comatch introduction. In particular, even
acceptance of every rfl probe would not justify a general
semantic identification or computational extensionality.

## 9. XXXVII-K: base change and dependent comatch introduction

The marked context construction admits a useful stability theorem
which is not a consequence of right adjointness alone. Let p:T->S
be ANY natural map of base presheaves, and M_p:M_T->M_S its
marked extension (precompose with D). For a presheaf family Y
over M_S there is a canonical isomorphism
  p^* j_(S)* Y  ~=  j_(T)* M_p^* Y
in E/T. In other words the marked right adjoint satisfies
the base-change formula for these particular squares of
categories of elements.

Proof: evaluate at (n,t) in el(T). Section 7 gives for the
left side the factors Y(n,S(pi_n)(p_n t)) and
Y(n-1,S(sigma_i)(p_n t)). For the right side it gives
Y(n,p_(n+1)(T(pi_n)t)) and
Y(n-1,p_n(T(sigma_i)t)). The two lists coincide by
naturality of p, for the fresh and every present factor.
The restriction formulas of section 7 are identical on the
two lists, since p commutes with all cube substitutions.
This proves a natural isomorphism, not merely pointwise
equipotence. For a composite of base maps these
isomorphisms compose by the same factor identifications;
the identity base map gives the identity identification.
This is the required coherence for reindexing the field
object along an arbitrary parameter substitution. It does
NOT state that any base map commutes with the recursive
child transition; if one also reindexes an entire coalgebra
signature, the child-base square must be respected.

For an arbitrary context presheaf Gamma over S with map p,
a section of j_(S)*Y over p is therefore equivalent to a
section of j_(T)*M_p^*Y for T=Gamma, hence, by the marked
adjunction, to a section of M_p^*Y over M_Gamma. This
describes comatch introduction as a natural family of
marked observations over the extended context. In the
fixed-point case X ~= H(X), a section of H(X) over p
is assembled into a section of X by the inverse
isomorphism. Evaluation at a marked observation recovers
the supplied section by the triangle identities for
j^* |- j_* and the fixed-point isomorphism. This gives
the external beta law for this one-step introduction.
No internal term or general syntactic eta rule is inferred.

At a generalized n-cell with prescribed relative boundary,
the pointwise decomposition gives n present clauses and
one fresh clause. A tuple is an extension of the boundary
exactly when its restrictions computed by section 7 agree
with the given faces. In particular fixing coordinate i
removes the i-th present factor; each surviving factor
must have the appropriate restriction. The fresh factor
must agree on every prescribed face with the corresponding
fresh factor there. These conditions are sufficient for
the element of j_*Y to have the given boundary because
restriction is computed by these very formulas, not by
an extra existential assembler. This is an external
dependent introduction rule over a fixed Y. For the
recursive case Y(X), the clause types include X-valued
children and all their dependencies. The proof does not
provide those child sections or a syntactic way to
construct variable-dimensional comatches. That is precisely
why the argument is semantic rather than an internal filler.

The dependent-field tests of XXXVII-J exercise a special
instance of this computation: at a degenerate marked
extension, evaluate the actual paired transport/lift/code
or child, then take its higher action. The predicted
projection along the new axis agrees by conversion.
Run 47643185548's formatter accepted all 166 expected-accept
sources, including all six dependent-field action tests,
the generic square degeneration and Edge discriminator;
the only errors in that job were two canonical layouts.
The full expected-outcome check is a separate obligation.

### Isolate the named-square conversion problem

There is a confound in the earlier square_fresh_bad probe:
the empty square was declared using an anonymous sig in
the comatch, while its predicted value used a second
anonymous sig. Narya explicitly documents generativity of
canonical type declarations in case trees (including
non-top-level declarations):
https://narya.readthedocs.io/en/latest/canonical-types.html
Thus the old failed conversion cannot be attributed solely
to failure of a permuted projection to reduce. Its neutral
head was observed, but the two code occurrences also need
not be judgmentally equal. Retain the earlier exact
negative regression, whose failure has this ambiguous
explanation.

New named_square_code.ny gives the empty higher universe
code a single explicit name NamedEmptySquare, uses exactly
that name in the fresh comatch clause and in its expected
value, and tests reduction of the closed higher observer.
It additionally attempts discrimination with the direct
higher universe in the transport motive, avoiding the
previous SquareFreshType alias there. This is a focused
expected-accept experiment. If it fails with a neutral
head even against the shared name, the new failure
cannot be explained by duplicate anonymous declarations.
If it succeeds, it gives a concrete positive square
calculation without a claim of general normalization.
The old E0000 anomaly remains recorded and is not
registered as an expected rejection.

The external base-change and introduction laws above
are established for the marked presheaf construction.
They do not identify the whole compiler with that
construction. In particular canonical-type generativity
requires an appropriate universe of codes (not an
identification of all isomorphic semantic types).
Native recursive definitions and the outer indexed-data
eliminators still require independent validation.

## 10. XXXVII-L: guarded corecursion as a coalgebra morphism

This is an external soundness argument for a specified class of
corecursive equations, not a proof that every definition accepted by
Narya is productive or normalising.

Let H be the marked functor of section 2, and Z its final coalgebra,
with out:Z -> HZ an isomorphism. A state object P over S has
an H-coalgebra structure exactly when the following are natural over
the marked parameter contexts:
  - right and left complete local tuple maps on j^*P and inputs;
  - a transition to P over the actual child state c(input).
By the adjunction, these are a single map gamma:P -> HP.
If the local outputs are already defined independently of the
recursive result and the recursive child is directly the recursive
function on the transitioned state, its equations are
  out f = H(f) gamma.
Finality gives a unique natural solution f:P -> Z. Equivalently
the finite-stage approximations are f_0:P->1 and
f_(n+1)=H(f_n) gamma; these form a compatible cone, so f is
obtained by the limit. The beta equations hold in the model
because the coalgebra morphism equation holds. This proof includes
all generalized input contexts; it is not a decreasing-cube-dimension
argument. It does not construct a syntactic outer equality between
two accepted definitions, and it does not justify equations in
which the result is used to compute the transition or inspected
before a guard.

### Exact instantiations and limitations

Read the actual source in fibrancy/foundations/fibrancy_transfer.ny,
comparison/backward_transfer.ny, comparison/inner_criterion.ny and
boundary/closed_lift_presentation.ny.

1. forward_transfer: P consists of (A,B,e,Af), mapped to B.
   The two local tuples are precisely the forward transport and
   transported lift; the transition is forward_child_state, at
   the two actual B inputs. Its .id.p is the direct recursive
   call with that state. This has the displayed guarded form
   for H_F. For forward_comparison use the same P mapped to the
   expanded comparison state via the interpreted transfer.
   The child's first fibrancy agrees by the transfer coalgebra
   equation; its .id.p is the comparison on the same transition.
   Thus the two-step interpretation gives the forward centre.
2. backward_transfer: P=(A,B,e,Bf) over A, with source-indexed
   child transition at the images e.to a0,a1 and the prescribed
   source paths e.fro_to. This also has the directly guarded form.
   For backward_comparison_at the state is larger:
   (A,B,e,Bf,Af,h:backward_transfer(...)=Af).
   In the diagonal equality interpretation h identifies Af with
   the interpreted transfer. The branch on h is legitimate if
   outer equality elimination has its standard diagonal semantics.
   At target input b0,b1 the code explicitly builds the function
   H of the two inverse-image fibres and the path p comparing
   the required and contracted selections. The recursive call
   receives the new Af and p as state. Neither computation of p
   nor its type uses the recursive comparison result. The fixed
   source first component, the child's base and both codes must
   be aligned via this actual path, not assumed judgmentally
   equal. The proposed model interprets the path by equality
   of the selected values; this makes the transition lie over
   the correct child base. This is conditional on interpretation
   of transfer, path algebra and inverse-image contraction.
3. fibrant_presented_over: P is the external dependent context
   of (S,T,m,s,X,e), mapped to X, including the full
   ClosedLiftPresentation m. The local outputs are the two
   supplied one-sided choices transported by e, and the child
   state is (S.0,T.0,m.0,k.fst,X.2 a b,composed equivalence),
   exactly the .id.p body. Crucially k is obtained from m.2.next
   and the transition retains its full equivalence, independent
   of the recursively produced fibrancy witness. This is a
   direct guarded coalgebra if the presentation and type
   classifier are interpreted. It does not produce the
   ClosedLiftPresentation needed for comparison fibrancy.

The new expected-accept module marked_corecursion.ny tests
the forward centre child equation on arbitrary base bridges,
the backward complete dependent pair path (via ordinary path
induction and the same ap_two/inverse-fibre contraction
used in backward_comparison_at), and the interpreter child
equation for arbitrary representation equivalences. These
are local native tests of the claimed recursive transitions,
not a proof of productivity or a general compiler soundness
theorem. In particular direct_forward/direct_backward at
prescribed boundaries and all their higher clauses still
require separate semantic analysis; the centre equations
do not by themselves establish arbitrary prescribed filling.

### Named-square result and outstanding compiler anomaly

The formatter of run 47643586160 reports no E0401 for the
shared-name computation in named_square_code.ny; it reports
only E0000 at the subsequent discriminator, even with the
explicit higher universe in the transport motive. The module
is not yet fully checked. Preserve the computation as an
expected accept and record the exact failed discriminator
below, rather than whitelist an internal compiler anomaly.
This is not proof that the anomaly is caused by the alias,
or that square separation has been established through
that evaluator. The original negative conversion regression
remains unchanged. The previous 177 outcomes are not changed.

```text
{` Use the explicit higher universe, not a type alias in the
motive. Do not assume either a general eta or code extensionality. `}
def named_empty_fresh_discriminate
  (p : eq (Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾)
        (square_fresh_value fresh_good) (square_fresh_value named_empty_fresh_square))
  : Empty
  ≔
  let v : rel Unit () () ≔ () in
  (outer.tr (Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾)
      (Q ↦ Q v v v v) (square_fresh_value fresh_good)
      (square_fresh_value named_empty_fresh_square) p ()) .ungel
```

Reported diagnostic: E0000, "anomaly: invalid type, has no
instantiation arguments", lines 34–36, lint job 146063263259.
This is a reproducible upstream question; no issue has been
filed. The removed statement was an unverified experiment,
not a previously accepted theorem. The shared-name result
and new corecursion tests require exact-head verification.

Remaining work: give a precise interpretation of native
indexed outer equality/transport in arbitrary higher contexts
(including this anomalous example), verify the full syntax
and type-code universe semantics, and isolate which recursive
definitions belong to the guarded class above. Even if all
of this succeeds it establishes model validity for the
indicated fragment, not syntactic normalization or
computational outer extensionality.

## 11. XXXVII-M: outer equality as a diagonal family

The following is an external interpretation of the particular
indexed inductive family declared in foundations/outer_fragment.ny:
  eq A a : A -> Type = data [rfl : eq A a a].
It is not a general semantics of indexed higher datatypes.

Let A be a family over a presheaf context Gamma. Regard it as
an object of E/Gamma. Interpret the total equality family as
the diagonal A -> A x_Gamma A. Over (gamma,a,b) at a stage n
its fibre is the singleton if a=b as elements of A_n(gamma),
and empty otherwise. Restriction is well-defined because
presheaf restriction preserves equality. This construction
is stable under base change, since diagonal and fibre product
commute with pullback. The rfl section is the unique point
of each diagonal fibre.

For the eliminator with arbitrary dependent motive P over
(gamma,a,b,p:eq a b), the inclusion of the reflexive context
(gamma,a) into the equality context is an isomorphism of
presheaves. Interpret the eliminator by pulling the given
reflexive branch back along its inverse. This is natural
under every substitution, and the beta law is the composite
of the two inverse maps. It applies equally when the context
contains higher cells of any dimension, and when A is a
dependent codata family already interpreted in E. It does
not rely on an extensionality rule for a syntactic codata
projection.

At a marked state bridge A2 over A0,A1, let endpoint equality
witnesses p0,p1 relate x0 to y0 and x1 to y1. A fibre of the
higher equality family is empty unless the endpoints agree
and the two complete A2 cells agree; if they do it is a
singleton. The usual two-endpoint transport tr2 identifies
the fibre at (x0,x1) with that at (y0,y1). Thus there is a
canonical isomorphism of proof families
  Br eq A2 u v p0 p1
    ~= eq (A2 y0 y1) (tr2 ... p0 p1 u) v.
It is compatible with restriction and with dependent
transport, since all these constructions come from diagonal
pullback. For higher dimensions the same argument applies
to any iterated relative fibre. This explains the graph
conversion used in bridge_equiv and reflect_boundary.
It is not a theorem that Narya judgmentally identifies
both types, or that the equality proofs of every type
are syntactically irrelevant.

The new expected-accept module foundations/outer_graph_equivalence.ny
tests the missing reverse round trip graph_round_back, the
coherent Eqv with its triangle, and the higher action of
outer.tr at unchanged endpoints with an arbitrary dependent
motive bridge. The last test compares actual higher transport
against transport in the fixed relative fibre, using the
graph-unbridge of the supplied outer equality. The proof
attempts use only the actual higher rfl constructor or
ordinary path induction, not outer codata extensionality.
These statements require exact-head verification.

An important distinction: the diagonal interpretation of
eq may validate equality of two nonconvertible native
comatches if they denote the same complete natural family.
That is sound as a model of intensional syntax; the converse
("semantically equal implies syntactically provable equal")
is a completeness claim and is not justified. In particular
terminality of the combined comparison coalgebra in this
model validates its outer contraction but does not construct
a contraction term in Narya.

Universe issue: the above works for an A already interpreted
as an object, including a type-code presheaf U if available.
It does not produce a strict, substitution-stable universe
of codes closed under the required higher codata, indexed
datatypes and dependent products. Separately generative
canonical declarations must be interpreted as codes rather
than indiscriminately equated because their decoded families
are isomorphic. A construction of such a universe and its
decoding relation, including the actual higher type-code
operations and size closure, remains necessary before we
can claim a model of the entire fragment. The E0000
named-square transport anomaly is an implementation
diagnostic, not a contradiction of the diagonal argument.
No new axiom or computation rule is introduced.

## 12. XXXVII-N: stratified code universe and size closure

See [XXXVII-STRATIFIED-UNIVERSE.md](XXXVII-STRATIFIED-UNIVERSE.md).
This note corrects the scope of the semantic construction:
current Narya's documented Type:Type is inconsistent; the
proposed model must be level-stratified. It constructs the
Hofmann–Streicher small-family classifier using actual slice
presheaves, its split decoding/substitution laws, explicit
marked higher-code instantiation and a relation-code
construction with the prescribed endpoint codes. It proves
smallness of the marked functors using the finite Yoneda
formula for j_* even over large state bases, and size
closure of their inverse omega final sequences. It includes
a declaration-level universe audit of the actual K/Q,
comparison, tower, interpreter and Root signatures. The
audit is a proposed level assignment, not elaboration of
all source or a proof that Type:Type is harmless. The
complete level-check of the dependency closure and actual
native signature interpretation remain open. The semantics
does not derive outer equality coinduction or inner universe
fibrancy. Negative conversion probes do not require every
nonconvertible pair to have distinct denotations.
