# XXXVIII-M — Finite-atlas guarded certificates

Continues XXXVIII-L in PR #8. The exact preceding head 6c3029ef
passed 189/189 expected Narya outcomes in run 47661784964; Narya
layout 0/178 violations. Apply the one exact Ruff formatting
hunk for dependent_cover.py. This increment is external.

## 1. Finite atlases and the marked request functor

Call a presheaf finitely charted if it is a finite union of
representable subobjects. The following facts depend on the
binary semicartesian cube category C used throughout, not on
arbitrary presheaf categories.

Every subobject of y_n is a finite union of faces. Indeed a
substitution alpha:m->n is a face inclusion after a projection
onto its distinct surviving variables, in the order needed
by the face. The projection is split epic (insert constants
for unused source variables). A sieve containing alpha must
therefore contain the face inclusion, and conversely. There
are only 3^n constant/free patterns. Consequently a subobject
of a finitely charted presheaf is again finitely charted and
there are finitely many such subobjects: each is determined
by its pullback to each of the finitely many charts.

Products of representables are finitely charted even though
y_a x y_b need not be representable in C. Use charts indexed
by partial matchings between the a and b output positions.
A chart has one free coordinate for each matched pair and
each unmatched position; its two projections duplicate only
across the factors, never within one factor. It is a mono,
since every chart coordinate is retained by one projection.
Every generalized pair of substitutions factors through such
a chart: match exactly the shared surviving variables, leave
constants in separate positions (equal constants may appear
more than once). The remaining joint surviving variables are
distinct. Thus there is a finite cover. By distributing a
product over the chart covers, finitely charted presheaves
are closed under binary products and hence finite pullbacks
as subobjects of products.

Marked restriction is closed on this class: precomposition
preserves subobjects and unions, and the one-mark splitting
of XXXVII-I is a finite coproduct of representables. The
dependent demand functor D = Sigma_c q_C^* j^* therefore
preserves finite chartedness when the child input presheaf
I_C has such an atlas. Indeed q_C^* is a pullback over the
marked base, and Sigma_c changes only the base map. Likewise
the local request objects q_d^* j^* X are finitely charted
when X and I_d are. These are statements of existence of
finite covers, not automatically an effective construction
when equality of arbitrary base data is unknown.

For effective use require explicit chart presentations and
a decidable way to compute the needed pullbacks and restrictions
at generic cells. E.g. for finitely charted base with given
overlap data, the equalities of chart representatives can be
checked in the finite face intersections; a pullback subobject
of a product chart is specified by its accepted generic faces.
For an arbitrary S the equality tests may instead be supplied
proof certificates. A finite atlas of the root cube does
not imply finite chartedness of the actual comparison input
presheaves, which include arbitrary type and term data.

## 2. A guarded relational certificate

Use the fixed external signature H(X)=O x R X in E/S of
XXXVIII-B, with D left adjoint to R. Suppose P and P' are two
finitely charted coalgebra state objects. A relation B is a
subobject of P x_S P'. Write p,p' for its projections. The
following obligations give a certificate without comparing
infinitely many completed higher objects:

* For each chart generator of q_d^* j^* B (both local
  directions), the actual local answers of P and P' agree in
  the same dependent local fibre over the shared input.
* For each chart generator of D B, the two child transitions
  (obtained by applying D p and D p') land in B.

These are necessary and sufficient for B to carry an
H-coalgebra structure with both projections coalgebra maps:
the observation maps agree by the generic tests and naturality;
the joint child map factors through B by the generic membership
tests and restriction stability. Adjunction turns this child
transition into the recursive component of the structure.
Finality then makes the two semantics maps agree on B.
Given boundary states mapping into B, all finite dependent
requests from those states agree, with no bound on history.

When the appropriate pullbacks, local equality tests and
membership tests are effective on generic charts, the largest
such relation can be computed by finite descending refinement.
Start with P x_S P'. Retain precisely the states whose all
generalized local answers agree and whose all generalized
child requests return to the current relation. This retention
defines a subpresheaf: a restriction has only requests
obtained by further restriction of the original generalized
state. For a generic state, use the finite marked and input
cover of its representable chart to check this universal
condition; a local equality need only be checked on the
generic input cells, and child closure only on their generic
successors. Thus each refinement is a finite operation and
the finite subobject lattice makes the sequence stationary.

Every bisimulation is retained by induction. Conversely a
stationary relation carries the structure just described.
It is also exactly the equality relation of the two final
semantics maps: their kernel pair over S is a bisimulation.
To see this, H preserves pullbacks: O x R(-) does so in the
slice (R is right adjoint and equal O coordinates are forced
in a pullback). The coalgebra structures on P,P' then give
a structure on the kernel pair, with projections coalgebra
maps. Alternatively, equality in the final product normal
form gives equality of local maps and of the semantics of
each corresponding child. This is a completeness claim for
the external final representation and effective presentations,
not a decision procedure for arbitrary native equality.

This theorem replaces the finite-history-control assumption of
XXXVIII-K with a finite subobject lattice of typed state pairs.
It allows nonconstant child input presheaves and dependent
local cells. It does not require finite mathematical values
in the local answer fibres. It still requires finite charted
state/input objects (or another verified invariant providing
the same finite search space).

## 3. Executable nonconstant-input calibration

guarded_cover.py uses terminal signature base, two state
presheaves each a coproduct of six copies of y_1, a child input
y_1 and a local input y_1 over the marked base (one local side;
the same example can be duplicated for two sides). A state
(q,a) at dimension m has a cube map a:m->1. On marking,
a:m+1->1. The child input p:m->1 becomes the actual next
state coordinate. The control advances up to 4 when the
marked coordinate is unused, and stays otherwise; control 5
is isolated. These rules are natural under residual
substitution: whether the mark is used is unchanged, and the
new state coordinate is precisely the restricted p.

The dependent local output has vertex base values 2+p(v);
on an edge e it has label L(q) if p e survives and 0 if
p e collapses. This is a natural instance of the dependent
edge family of XXXVIII-L, with bounds respected. Every
control has the same base values; different labels can be
detected only by higher cells. The reference uses label 1
everywhere; the good variant uses 2 only at isolated control
5, and the mutant uses 2 at control 4.

The pair presheaf y_1 x y_1 has ten canonical generic
supports (four constant pairs, five one-variable patterns
and one two-distinct-variable pattern). Each determines a
representable chart. A subobject is specified by the
downward-closed set of such supports; duplicates across
charts are accounted for by the canonical support. For
a pair chart of dimension d, the marked restriction
times the parameter y_1 has at most d+1 used residual
coordinates. Enumerate all joint generic supports up to
that bound, keeping the marked coordinate distinct.
Every larger generalized request is a restriction of a
listed one: remove unused residual variables, preserve
the mark and the distinct/shared variables. Hence the
generic tests cover every dimension. The implementation
checks downward closure of each successive candidate set.

The locally executed script produced:

    10 pair charts; 150 generic marked requests
    compatible relation sizes: [300, 300]
    mutant relation sizes: [300, 240, 180, 120, 60, 60]
    initial diagonal accepted; delayed edge mismatch rejected at length four

The starting candidate set has 360 generic pair/control
nodes, 6*6*10. The first entry in each list is after the
first refinement; the repeated last entry is the fixed
point. The good initial diagonal is contained in the
largest relation; the mutant loses all three initial
diagonal supports. A concrete counterexample starts
at dimension one, repeatedly makes a fresh request
with p the residual variable, and observes the edge
after four transitions. It has identical vertex base
values at every step but different edge labels at the
fourth. Even an initial constant coordinate can be
tested at a higher residual dimension via degeneration;
hence checking only zero-dimensional local answers of
a vertex would be insufficient.

The finite search is not simply a test with a depth bound.
The proof of the finite subobject lattice and coverage
of generic requests justifies the all-history property.
The script's finite example does not exercise an arbitrary
dependent input over a nonterminal signature base: p is
a nonconstant cubical parameter, and the local result type
depends on p, but the input presheaf is a product over a
terminal base. It is also not a model of native Narya codata.

## 4. Next obstruction and research direction

The certificate theorem does not give an effective finite
atlas for comparison state and input presheaves containing
arbitrary types and inverse-image paths. Rather than impose
an artificial finite-state restriction on mathematical types,
investigate symbolic guarded relations with quantified typed
parameters and generic transition proof terms. For the actual
comparison signature the terminal local fibres remove the
local equality obstacle externally; the remaining issue
is a computationally faithful relative introduction and
dependent substitution rule. The native observation machine
provides typed transitions but not realization or general
conversion. The next checkpoint should isolate the
relational certificate in that actual signature, and make
explicit whether any proposed introduction is a new calculus
rule or a derived native construction. Computational
univalence and unconditional ComparisonDiagonalLifts
remain open.

No native declarations or manifest changes. The new script
was executed locally and its committed bytes are verified.
Exact-head CI and Python formatting remain required.
