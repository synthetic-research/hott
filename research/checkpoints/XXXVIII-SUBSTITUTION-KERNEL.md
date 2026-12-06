# XXXVIII-K — A decidable crossing certificate for a restricted request language

Continue XXXVIII in PR #8. Previous head 0efb257f passed 189 expected
mathematical outcomes (run 47660368618, pinned Narya); lint required
12 layout hunks in guarded_present_crossings.ny, applied exactly.
The present checkpoint adds an external executable fragment, not
another native comatch or a new theorem about native realization.

## 1. Canonical substitutions and request states

Fix an external root dimension N and a face union F in y_N.
A substitution alpha:m->N is a tuple of constants and distinct
input variables; type checking is a finite range/injectivity
test. Composition alpha beta substitutes each entry of alpha
using beta, leaving constants fixed. Identity and associativity
follow entrywise. Extension by k unchanged marked variables
commutes with composition and identity by the same argument.

For alpha:m+k->N split its tuple into the partial injection
of the last k variables into output positions, and the residual
tuple beta:m->N-|J|. Join inserts the marked variables in their
original positions. Split/join are inverse on valid data, and
residual substitution gamma leaves J unchanged and composes
beta with gamma. This implements the earlier external
factorization, including all residual permutations, degeneracies
and face substitutions, not just adjacent faces.

A request state retains alpha, the ordered child-choice history
h of length k, and its boundary-membership bit. The residual
dimension is alpha.source-k. The newest mark is prepended to the
history so that marks are in coordinate order; the automaton
reads that history in reverse chronological storage order
(i.e. oldest choice first). Taking a child moves the last
residual coordinate into the marked block and prepends the new
choice without changing alpha. A residual substitution gamma
restricts alpha by gamma+id_k. Normalization recomputes the
membership bit: reuse iff alpha has a prescribed constant in
a prescribed output position. Membership is restriction-stable.
Thus normalization is idempotent, restriction composes exactly,
and child/restriction commute when the substitution retains
the new marked variable. This follows by composition of
extended substitutions, with the same alpha and history at
the end of both paths.

A reused state here is a handle to a fixed prescribed program
evaluated on the restricted request, not an arbitrary opaque
native Z value. The state normal form is a finite syntactic
one for that restricted representation; two different handles
could denote the same value. This is not a decision procedure
for equality of arbitrary higher objects or a canonical
presentation of the whole pushout of XXXVIII-D.

## 2. A local-answer grammar admitting a finite certificate

Use terminal base, two constant child choices and two local
sides. At residual dimension m the local value is a bit at
each residual vertex (the vertex-labelling presheaf). A program
has finitely many control states, a specified total two-choice
transition table with initial state zero, and for each control
state a total bit table on (p,d), where p is in {0,1,*}^N
and d is a local side. At a terminal local request the marked
block consists of the k child marks plus one local mark.
For each residual vertex, compose alpha with that vertex
and the identity on these marks. The resulting tuple contains
constants and distinct marked variables only. Replace each
marked variable with * to obtain p. Output the table bit at
the control state reached by the child history. The grammar
forgets identities of surviving marked variables in the local
table, deliberately retaining only their positions. It is a
strict restriction, not a general dependent comparison program.

Every such program is natural on residual substitutions:
evaluation at a vertex after restriction equals evaluation
at its image vertex before restriction, by tuple composition.
The history and control state do not change under restriction.
In particular there is no extra equality search for checking
naturality of arbitrary local functions in this grammar.

Let g be the generated program, b the prescribed program
(restricted to F). Dispatch to b on boundary request states,
and g elsewhere. The exact compatibility condition is equality
of their local answers on all prescribed requests. If this
holds, the only nontrivial crossing case of XXXVIII-C holds:
restricting a generated answer into the boundary gives the
generated program's restricted value, which equals the
prescribed one. On the boundary both use b; outside both use
g. Child transition and reuse preserve membership; the local
answers and child transitions therefore define the restricted
relative decoder on every finite request.

## 3. Sound and complete certificate search for this grammar

Let Q_g,Q_b be the finite control sets. Search the reachable
graph on

    Q_g x Q_b x {0,...,N},

starting at the two initial controls and counter 0. Each child
choice advances both controls and increments the counter,
saturating at N. The counter records min(N,k) for history
length k. At every reachable vertex, test every p with at most
k+1 stars (using the saturated counter) and satisfying the
face predicate, and both local sides. Reject if the two table
bits differ. Store the actual traversed history to return a
counterexample. Otherwise continue until no new vertex remains.

Termination: at most |Q_g||Q_b|(N+1) distinct graph vertices;
each examines at most 2*3^N table entries and two successors.
This is a decision procedure for equality on the prescribed
local answers of these programs, not bounded model checking.

Soundness: every finite history reaches a searched vertex.
Every zero-residual vertex pattern of a request with that
history has at most k+1 stars because distinct marks cannot
be duplicated. The saturated counter loses no realizability
information since no pattern has more than N stars. Boundary
membership is exactly the constant-face predicate on p.
All prescribed vertex bits therefore agree, hence all
prescribed local labellings agree at every residual dimension.

Completeness: each visited graph vertex has a real history
of length k (store it even when the counter has saturated).
Every tested pattern is realized by a semicartesian map from
the k+1 marked variables: assign distinct marked indices to
the star positions, constants elsewhere. A failing table
entry thus supplies a concrete zero-residual prescribed
request and side witnessing disagreement. Conversely a
disagreement of local labellings has a disagreeing vertex,
giving a tested pattern. The result is exact for this grammar.

Indeed each prescribed zero-residual pattern has an interior
predecessor in an enlarged residual context: replace each
constant occupying a prescribed face position by a distinct
new residual variable, then restrict those variables back
to their constants. Preserve all marked variables. This
exhibits the failed boundary bit as an actual crossing
failure of the dispatch rule, not merely a table disagreement
on an unreachable pattern. There is no requirement to bound
the intermediate residual dimension for this theorem.

This addresses a precise weakness in previous work: we now
have an unbounded, decidable compatibility check for a
nonterminal observation fragment, not just a finite list of
examples or a condition that itself requires semantic
equality of arbitrary functions. It is a small automata
argument; no novelty claim about automata equivalence.

## 4. Executable evidence

Run python research/checkpoints/substitution_kernel.py.
The code validates canonical substitutions and table shapes
using assertions; it is a research experiment, not a
hardened parser (do not run with Python -O).
Root dimension 2, face union x0=0 or x1=1, bounded
regression residual dimensions 0..2 (second composition
source 0..1), child history length 0..2:

    18130 composition, 2242 marked factorization, 342 mode crossings
    17716 observation restrictions, 17716 child restrictions
    unbounded certificate accepted; delayed mismatch rejected at history length 4

The positive example has five control states and generated
and prescribed programs that differ outside the face union.
A mutant changes the boundary table only at control state 4,
which takes four child choices to reach. The finite graph
certificate rejects that mutant despite the shorter regression
bound. The proof in section 3, not these regression counts,
justifies the all-history claim. The program bytes were tested
locally; Python formatting and exact-head CI remain required.

## 5. Limit and next objective

This fragment is genuinely computational but far too small
to express the actual comparison signatures: it has constant
child choices, finite-state histories and bit labellings,
not arbitrary dependent tuple fibres, inverse-image paths or
universe-valued local observations. It does not implement
an arbitrary native reused witness, dependent elimination,
outer equality computation or judgmental conversion of
native codata. There are no changes to Narya expectations.

The next investigation should generalize the certificate
language by replacing finite bit tables with typed local
programs whose generator restriction laws are obtained from
their syntax. The typed native crossing probes at the
preceding checkpoint provide examples of those laws. The
comparison application still needs a faithful interpretation
of dependent child grids and local answers and a justified
introduction/realization rule. Do not simply posit a map
from generated programs to TowerFibre. ComparisonDiagonalLifts
and computational univalence remain open.
