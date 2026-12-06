# XXXVIII-L — Structural local certificates on representable covers

Continue XXXVIII in PR #8. Separate finite presentation of a local
request domain from finiteness of mathematical values in its fibres.
The former can give a finite structural certificate without reducing
the latter to bit tables.

## 1. Dependent local gluing rule

Work in the same binary semicartesian presheaf category E, with
a supplied base S and dependent local answer T -> S. Given a
finite cover of U by subobjects U_i isomorphic to representables
y_(d_i), suppose each nonempty pairwise intersection U_i x_U U_j
is representable (or itself supplied with a finite representable
cover). A base map s:U->S is fixed.

By Yoneda a local section on U_i is exactly a cell t_i in T(d_i)
over the generic base cell s_i in S(d_i). A certificate consists
of these typed cells and, on each generic overlap cell, equality
of their two actual restrictions in the SAME dependent fibre.
It is not enough to check their base projections, vertex values,
or equality after forgetting the dependent code.

Necessity follows by restriction of a section. For sufficiency,
at each generalized element a in U(m), choose a chart containing
a and restrict its t_i along the unique factorization of a into
that chart. Two choices agree: a lies in their intersection,
so factors through one of the overlap generators and the
certificate equality restricts to equality at a. Naturality
follows by using the original chart for any further restriction
and composing its factorization. This defines a unique section
of T over s. No triple-overlap certificate is needed for equality
of maps in this ordinary presheaf model; agreement on pairwise
overlaps suffices. This is a descent calculation for sections,
not a new type-theoretic equality rule.

For a face union inside y_N, a chart is specified by a tuple of
fixed constants and free coordinates. Factorization through its
inclusion tests that every fixed output is that constant;
delete those entries to obtain the unique residual map. Two
charts intersect in the chart fixing the union of their constant
assignments, unless the assignments conflict, in which case the
intersection is empty. Thus all generic overlap obligations are
computed by a finite algorithm. This test is valid on arbitrary
generalized elements, including degenerate ones.

This permits arbitrary dependent T and arbitrary mathematical
cells t_i, not merely finite values, provided the chosen local
language can check their typing and the indicated restriction
equalities. In an intensional implementation one may require
judgmental equality in a decidable fragment or supplied checked
proof terms with an interpretation of their equality into the
model. The theorem itself does NOT decide equality in an
arbitrary presheaf or supply native judgmental conversion.
A proof of propositional equality need not give the desired
native boundary reduction.

## 2. A typed non-vertex-determined calibration

Use S(m) = Nat^{vertices(m)}. At s in S(m) define T_s(m) to be
labellings of all elementary edges e of m by naturals bounded
by min(s(e0), s(e1)). Restriction of the base is precomposition
on vertices. Restriction of an edge label along alpha uses the
label of its composite edge when nonconstant, or zero when the
edge collapses. The bound is preserved: on a surviving edge
the endpoints are precisely the restricted endpoints; on a
collapsed edge the zero label is admissible. Identity and
composition follow from the same constant/edge dichotomy as
XXXVIII-A. Hence T is a genuine dependent presheaf over S.
The base and total value types are not uniformly finite:
already a vertex may carry any natural, and edge bounds grow
with the base. Its higher data are not determined by vertices.

Fix a root base cell s in dimension N. Given typed cells on a
compatible face union, extend their labels by using the supplied
label on every covered elementary edge and zero on uncovered
edges. Overlaps imply independence of the chosen chart.
This yields an actual cell over the fixed base, with precisely
the prescribed restrictions. No equality of completed recursive
objects is involved. This construction is for this special
dependent edge family only, not an extension theorem for all
dependent T. It need not be invariant under arbitrary change of
root dimension and newly chosen face union; the resulting
section itself is natural under restriction.

The executable dependent_cover.py calibrates this rule on a
three-dimensional root, three overlapping faces, and nonconstant
natural base values. A mutation changes an edge on an overlap
while preserving every vertex base value. The generic overlap
checker rejects it. Two distinct complete extensions of the
same boundary exhibit that gluing need not impose subsingleton
fibres. Local execution (against the locally tested XXXVIII-K
dependency, before its formatting-only patch) passed 144 face
factorizations, 7540 restriction checks and 1485 crossings.
The residual dimensions were 0..3, with the second restriction
source in 0..2. These finite checks supplement the proof.

## 3. Relationship with the request calculus

For each d,k the actual local request object W_(d,k)(A) lies over
I_d. Whenever it has a specified finite representable subobject
cover with computed overlaps, the gluing rule checks local
answer programs using typed generic cells. In the special case
of a representable request summand, the prescribed face union
from XXXVIII-C has exactly the computed face-chart structure.
The cover of the WHOLE dependent request object does not follow
from this: the input fibres over those summands may be arbitrary
presheaves. Do not mistake a finite cover of the underlying
cube for a finite cover of all dependent input grids.

A structural program language could construct natural sections
using these charts, restriction, pairing in dependent sums,
and composition of supplied natural typed maps. Composition
and dependent pairing preserve naturality by their defining
equations. For a boundary crossing, supply the local overlap
certificate rather than compare completed observation programs.
To obtain an unbounded guarded certificate, the transition
language must also preserve the certified chart structure
(for example a finite graph of such typed chart states with
checked transition maps). The present result does not prove
that arbitrary dependent requests have such finite
presentations, nor that the finite-control search of XXXVIII-K
remains complete with arbitrary dependent states.

For the actual comparison tuples the external terminality
proof supplies the unique local section without a finiteness
hypothesis. The checked native boundary_contraction_n supplies
local inhabitants at arbitrary prescribed full boundaries.
The open bridge is not another pointwise existence theorem:
it is a typed introduction with substitution-stable computation
for these actual dependent local programs. A structural local
certificate may be a premise of that rule; it is not itself a
native realization into TowerFibre. No claim of decidable
conversion, computational univalence or unconditional
ComparisonDiagonalLifts.

## 4. Verification scope

No Narya declaration or manifest change. Apply six exact Ruff
layout hunks in substitution_kernel.py from run 47661076343
(including trailing commas). The Narya lint of that run
reported 0 of 178 files noncanonical. New script locally tested;
combined-head CI and Python lint remain required.
