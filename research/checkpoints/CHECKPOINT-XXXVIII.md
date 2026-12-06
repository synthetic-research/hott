# Checkpoint XXXVIII-A — Direct computational boundary extension

Baseline: main a7d1446, merged PR #6. The post-merge CI run
47653399898 succeeded. Continue with the current vocabulary, not
the earlier names in the historical notes.

## Research objective and scope

Construct ComparisonDiagonalLifts, or an independently justified
computational extension that constructs it. The checked mutual
derivability with ComparisonBisimulation remains the exact target;
ForwardReplacementUnit and BackwardReplacementUnit are sufficient,
not known necessary. Do not assume observation eta, unrestricted
coinductive extensionality, or arbitrary complete-boundary filling
for general mathematical types.

This checkpoint has two external theorems: direct local terminality
in the proposed marked-operation semantics, and a presheaf separation
between full filling and outer uniqueness, including a particular
nonunital replacement. Neither is a new native proof of comparison
fibrancy. No Narya declarations, verification expectations, or
compiler pins are changed.

## 1. Direct local terminality, without SectionSpec.c

Work in the stratified presheaf setting of XXXVII-N. Use the
specified diagonal interpretation of outer eq and eqd. Assume
the underlying types, relative codes, equivalence data and supplied
fibrancy observations have the interpretations described in
XXXVII-MARKED-AXIS-COALGEBRA.md. We do not assume soundness of
the native contraction proofs, the comparison finality conclusion,
the replacement units, or a general native syntax-to-model theorem.

### Graph lemma in a presheaf slice

Let P over X and Q over Y be families in a presheaf slice.
Let e:X->Y and F:P->e^*Q be maps over the prescribed base.
Write E:sum_X P -> sum_Y Q for (x,u) |-> (e(x),F_x(u)).
Under diagonal equality, for z=(x,u), w=(y,v), the family

    sum_(p:eq_Y(e(x),y)) eqd_Q(p,F_x(u),v)

is canonically isomorphic to eq_(sum_Y Q)(E(z),w).
At each generalized element, the first equality is empty unless
e(x)=y, in which case p is unique and transport in Q is the
identity on the common fibre. The second equality is then empty
unless F_x(u)=v, in which case its witness is also unique.
Thus the code family is exactly the diagonal of the dependent
pair of observations, as a subterminal family. The isomorphism
is natural because restriction preserves both components and
their equality, and the unique proof elements restrict to the
unique proof elements. This proof uses no function extensionality
or native local contraction.

For a fixed z, the graph family sum_w eq(E(z),w) has exactly
one point, (E(z),*), naturally in z and all parameters. No
invertibility is necessary. For a fixed w, the fibre family
sum_z eq(E(z),w) has exactly one point if E is an isomorphism,
(E^{-1}(w),*), naturally in w and the parameters.

### The four actual local signatures

Sources: fibrancy/comparison/forward_specs.ny,
fibrancy/comparison/backward_specs.ny and
fibrancy/boundary/compatible_sections.ny. The latter defines
Tuple(s,a)=Pair(s.O(s.e.to a))(s.Code a).

At an arbitrary generalized marked state and source right input
a:A0 set

    X_R(a) = sum_(x:A1) A2(a,x)
    Y_R(a) = sum_(y:B1) B2(e0.to a,y)
    E_R(a)(x,u) = (e1.to x, e2.to u).

For a source left input a:A1 set

    X_L(a) = sum_(x:A0) A2(x,a)
    Y_L(a) = sum_(y:B0) B2(y,e1.to a)
    E_L(a)(x,u) = (e0.to x, e2.to u).

These are families over the actual source input presheaves,
not just over the global elements at dimension zero. Their
actions on arbitrary residual substitutions are the actions of
the decoded types, relative families and given equivalences.
The relative component e2.to is taken at the two actual source
endpoints; it is not a map of arbitrary uninstantiated codes.

In the diagonal interpretation, the endpoint inverse laws of
e0 and e1 give actual equalities. The higher inverse laws of
e2 give actual equalities of the entire relative cells, with
the endpoints aligned by those inverse laws. To see this
directly, the diagonal equality family at a generalized bridge
is inhabited only when the two entire cells are equal, by
restriction of the diagonal. Hence at image endpoints
A2(a,x) -> B2(e0.to a,e1.to x) is an isomorphism, with
inverse e2.fro. Both endpoints of the inverse are the original
ones because e_i.fro(e_i.to a_i)=a_i. This uses the semantic
interpretation of Eqv and its actual higher action, not the
native proof point_eqv or the backward_obs_fibre_contr lemma.
For example E_R^{-1}(y,v)=(e1.fro y,e2.fro v) where the
second source endpoint is identified using the inverse law.
The construction is natural; e_i and e2 are maps of the
generalized input families, and their inverses are too.
Similarly for E_L. Invertibility is needed only in the
backward argument.

The supplied forward Af2 determines

    x_R=(Af2.trr a,Af2.liftr a) in X_R(a)
    x_L=(Af2.trl a,Af2.liftl a) in X_L(a).

Unfold forward_right_spec: O(e0.to a)=Y_R(a), and Code is
precisely the pair of equality and dependent equality from
E_R(x_R) to the unknown z:Y_R(a). Hence Tuple is the graph
family over x_R. Unfold forward_left_spec: O(e1.to a)=Y_L(a)
and its Code is the same graph construction for E_L(x_L).

The supplied backward Bf2 determines

    y_R=(Bf2.trr(e0.to a),Bf2.liftr(e0.to a)) in Y_R(a)
    y_L=(Bf2.trl(e1.to a),Bf2.liftl(e1.to a)) in Y_L(a).

Both backward specs deliberately use id_eqv on the source
input, so O(a)=X_R(a) or X_L(a), NOT a newly chosen inverse
input at the endpoint. Their Code is the pair of equality
and dependent equality from E_R(z) or E_L(z) to y_R or y_L.
Thus Tuple is the fibre of the corresponding isomorphism
over the supplied target observation.

All four identifications are natural over the corresponding
marked input presheaves. Each centre and its two proof codes
are uniquely determined at every generalized element.
Consequently the four complete tuple families are terminal
in their respective slices. This proves directly the local
terminality used in section 4 of the XXXVII marked-axis note,
without SectionSpec.c, local_right, local_left, point_eqv,
backward_obs_fibre_contr or a native proof's soundness.

### Consequence and precise limit

In the proposed combined marked-operation signatures,
dependent product over the input projections preserves the
terminal families; j_* does too. Thus H_+(1)=1 and H_-(1)=1
up to canonical isomorphism. The terminal object equipped
with its unique coalgebra structure is final: the unique
map to it from each coalgebra necessarily commutes with the
structure maps because the codomain H(1) is terminal.
The two-stage dependent-total finality proof of XXXVII-H
now needs only the interpretation of the signatures and
the underlying type/equivalence/observation data, not
the interpretation of the local contraction proofs.

This is a strengthened external conditional theorem. It
does not prove native higher-codata soundness, stratification
of all source, or syntactic outer subsingletonness. It cannot
justify adding a computing equality constructor by itself.
It explains why one can seek direct filling specifically
for comparison signatures rather than for arbitrary types.

## 2. Explicit edge tags over the same cube category

Use the binary semicartesian cube category C with constants
0,1 and distinct input variables. An elementary edge of an
n-cube is a map e:1->n that uses the single input variable,
so it specifies one free coordinate and constants for the
other n-1 coordinates. Denote this finite set by E(n).
Define

    K(n) = {0,1}^{E(n)}.

For alpha:m->n and w in K(n), define restriction

    K(alpha)(w)(e) = w(alpha e) if alpha e is an elementary edge,
                   0          if alpha e is constant.

The rule includes all faces, degeneracies and permutations.
Every composite with an elementary edge is either elementary
or constant; precomposition of a constant remains constant.
For beta:l->m, if beta e is constant then both successive
and direct restriction return zero. If beta e is an edge
then both return the value at alpha beta e or zero according
to the same test. Identity is immediate. Therefore K is a
presheaf, not just a sequence of sets of cells.

K(0) is a singleton, K(1) has two edges over its unique
vertex, and the degenerate edge is 0. This is the 1-coskeleton
of the indicated reflexive graph, with the specified degeneracy:
a natural assignment on maps from dimensions 0 and 1 is
exactly an arbitrary choice of a bit at each elementary
edge and the fixed zero at each constant edge. The explicit
formula suffices without invoking the coskeleton result.

### Complete boundary filling, with generalized parameters

For a fixed n-cube, a compatible complete boundary is a
family of face labellings agreeing on intersections. If n>=2
every elementary edge is contained in at least one face.
When an edge lies in multiple faces, compatibility fixes the
same bit. Therefore there is exactly one extension, given
by the union of the face labels. For n=1 there are two
possible extensions; choose zero. At n=0 there is one point.

More generally take n unmarked parameters and k marked axes.
Prescribe every face at 0 and 1 of the k marked coordinates,
with all compatibility equalities. For k>=2 every edge lies
in at least one of those faces (an edge varies in at most
one coordinate), so the same union gives a unique filler.
For k=1 only edges parallel to the marked axis are free,
one for every vertex of the residual n-cube. Choose zero
on those edges. For k=0 there are no constraints; choose
the all-zero n-cube.

These chosen extensions are natural under arbitrary residual
semicartesian maps alpha extended by the identities of the
marked coordinates. Such a map sends a marked-parallel edge
to an edge parallel to that same marked axis; an edge in a
prescribed marked face goes to an edge in that face or a
constant, and restriction of the prescribed label is the
corresponding bit or zero. Thus the filling operation is a
natural family in the residual parameters, not just existence
at each closed dimension. Permuting the marked axes also
preserves the rule. No naturality under deleting a marked
axis as an operation of the same arity is asserted.

In particular the constant dependent family with fibre K
over a terminal base has complete boundary fillers for every
external number of marked axes, compatible with residual
substitution. Its fibre at a prescribed one-dimensional
boundary over the unique vertex is not outer subsingleton:
the two elementary edge bits are distinct in diagonal equality.
This is an external separation, not an internally defined
Dim term in native Narya. The dimension is external here,
and a full native interpretation has not been given.

### Two replacements of the same witness

At residual context n, take w in K(n+1) and independent
new endpoint cells a,b in K(n). The last axis is marked.
Define P_keep(w,a,b) and P_zero(w,a,b) as follows.
An elementary edge in the last-axis face 0 takes its bit
from a; in face 1 it takes its bit from b. A parallel
edge takes its old bit from w for P_keep and zero for
P_zero. Every elementary edge is of exactly one kind.
Both maps return an element with the exact new endpoint
cells. Both are natural under residual substitutions
alpha+id: on endpoint edges this is the naturality of
restriction, including its constant case, and on parallel
edges it follows because the marked variable survives.
They need no equality correction in this external model.

When a,b are the original endpoints, P_keep returns w
exactly. P_zero fails the self-unit already at n=0: let
w label its elementary edge 1. Then P_zero produces 0,
which is not equal to 1 in diagonal equality. Nevertheless
K has all the complete fillers above.

This establishes that complete filling does not force
the unit of an arbitrary specified replacement. It does
NOT show that no unital replacement exists (P_keep is one).
It also does not refute the actual forward/backward units:
we have not interpreted their algorithms as either of
these maps. A model of nonfinal native higher codata must
validate dependent comatch, arbitrary substitutions and
recursive equations, not just have a tag and an H-coalgebra
structure. Taking a product with K and resetting every
tag could violate those rules. Independence is still open.

## 3. Executable finite checks

See edge_tags.py alongside this note. It checks the exact
substitution formula by exhaustive composition of cube
maps and all cell labels in dimensions 0..2 (7480 cases).
It checks both replacements, exact prescribed endpoints,
naturality for residual dimensions 0..1 restricted from
contexts 0..2 (1164 cases), marked face coverage for
n<=1 and 2<=k<=3, and the failed reset unit versus the
preserving unit. Run with Python 3.10+:

    python research/checkpoints/edge_tags.py

This is a finite calibration of the external construction,
not the proof of its unbounded properties; those are given
above. It is not part of the pinned Narya test manifest.

## 4. Next computational question

The exact native interface already exists: DiagonalLifts G
in comparison/diagonal_lifts.ny and the interpreter of
ClosedLiftPresentation in boundary/closed_lift_presentation.ny.
Do not invent an equivalent assumption and call it a
solution. A useful next result would be a smaller closed
representation of actual prescribed relative witnesses:
- The state records the prescribed mathematical base,
  all existing faces, complete marked input grids and the
  dependent pair of recursive child components.
- A transition computes local complete tuple data and
  the next state, retaining prescribed faces; the
  distinguished-axis permutations and residual restrictions
  have explicit laws.
- The output is interpreted as an actual native relative
  witness, not just its longitudinal observations.
  Alternatively specify a stratified computational calculus
  with an explicit typed assembly rule and its reductions.

The positive model shows a semantic uniqueness criterion
for this restricted class. The negative model prevents
silently promoting generic filling to equality or the
unit of a chosen operation. Both constrain the eventual
assembly rule. A native direct proof, a faithful boundary
representation, productive corecursion and the required
universe-level audit remain open. No claim of a new
foundational calculus or computational univalence yet.
