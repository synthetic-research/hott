# Checkpoint XXII — fixed-signature fibrancy interpreter and one-sided tower lifts

## Status

The XXI exact-head reference run 47548738725 passed 90/90
registered tests, including expected negative controls. The downloaded
report records commit 2d4dc8f4895252d2fc6494e75e733543014a47e4770b92f7b0d21ce6129d6eec,
no uncommitted source, and pinned executable SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
XXII was developed against its private iteration bundle with
that exact Narya 900e3a04 binary. Four positive source modules
were accepted, including the final versions of the two tower
specialisations and the example module. The new negative control
produces the intended E0401 conversion rejection, after defining
the full forwarding comatch. The five Git blobs match the checked
bytes. All five are registered for the next reference CI.

XXII provides a different route to the original higher bisimulation:
a fixed-signature higher coalgebra and its actual isFibrant
interpreter, specialised to the comparison boundary towers.
It is conditional on one-sided lifts at arbitrary internal depth.
Neither these uniform lifts nor the original uniform first-component
sections of XXI are yet constructed. This checkpoint does not
assert a proof of the unconditional comparison theorem.

## 1. The fixed signature

closed_lift_presentation.ny defines ClosedLiftPresentation(S,T),
where T:S->Type. Its two higher lift methods are

    right.p : (s0:S.0) (s1:S.1) (s2:S.2 s0 s1) (a:T.0 s0)
                  -> Pair (T.1 s1) (b -> T.2 s2 a b)
    left.p  : (s0:S.0) (s1:S.1) (s2:S.2 s0 s1) (b:T.1 s1)
                  -> Pair (T.0 s0) (a -> T.2 s2 a b).

Thus only one endpoint witness is prescribed. The opposite
endpoint witness and an entire compatible bridge are returned.
The third method next.p, with both endpoints prescribed, returns
a new state of S.0 and a full outer equivalence between its
fibre and the relative fibre T.2 s2 a b. This is representation
closure, not an inverse to the projection of a higher-codata
value onto ordinary observations.

fibrant_presented_over interprets this interface directly into
isFibrant X, carrying an Eqv(T(s),X) as an input to the
corecursive state. The ordinary transport and lift clauses use
the two operations and the equivalence. The id.p clause uses
next.p, composes the full child representation with next of
the supplied equivalence, and calls the interpreter directly
on the represented child. There is no call to a variable-index
comatch, no outer transport of a recursively obtained fibrancy
witness, and no assumed codata eta law.

The two generic conversion laws presented_right_law and
presented_left_law compute the paired transport and lift
operations by rfl. at arbitrary nondegenerate bridges of
states, even when the two presentation parameter types are
different. They use the identity outer representation;
we do not assert an eta or conversion theorem for the entire
output witness.

## 2. Actual comparison towers

tower_lifts.ny defines LiftOps(S,T), the ordinary record of
right and left lift functions on a *fixed* state family.
For a closed family G, set S=TowerBase(G) and T=TowerFibre(G).
The tower from XVII is closed under arbitrary prescribed
relative fibres by tower_next.

In particular ForwardFamily and BackwardFamily are closed
constants. Their tower lift records can instantiate the
three-method higher presentation without having to introduce
a dimension-polymorphic comatch: right.p and left.p use the
left endpoint's supplied ordinary record d.0, whose domain
already includes the two actual tower states and the actual
bridge between them. next.p is tower_next on the corresponding
closed family. This use of d.0 is specific to the fixed closed
families. It is not an assertion that ordinary LiftOps for a
varying family can lift to a heterogeneous bridge of families.

forward_presented_fibrant and backward_presented_fibrant
therefore construct actual fibrancy witnesses of the full tower
fibres from the supplied lift operations. The interpreter has
one fixed five-clause comatch, independent of the state's
internal dimension. Its fresh id.p clause is closed by the
full equivalence supplied by tower_next.

At dimension zero these fibrancy witnesses are for the full
original ForwardFibre and BackFibre. The already checked
inner contractions from XIV and the fibrancy criterion
fib_bisim_from_fibre_fibrancy convert them into the original
specialised higher bisimulation. tower_lifts_to_bisim proves
this implication, not an inhabitant of TowerLiftPair.

Conversely, tower_lifts_from_bisim uses XVII's AllFillers:
choose the missing endpoint and apply the next-boundary
filler, using tower_next to represent the complete bridge.
Thus the lift criterion has the same provability strength as
FibBisimulation. No equivalence of witness types is asserted.

## 3. Common internal dimension suffices

diagonal_lifts.ny eliminates even the requirement to handle
different dimension indices directly in the ordinary lift data.
Define

    DiagonalLifts(G) = (n:Dim) ->
      LiftOps(base(boundary_n n G), fibre(boundary_n n G)).

TowerRight and TowerLeft give the exact motives for lifting
such operations across mixed-index tower bridges. As in XVII,
dim_bridge_elim inducts on the actual bridge of Dim, not on
the mathematical boundary states or their witnesses. At a
diagonal dimension bridge the motives are exactly the stated
one-sided operations. diagonal_tower_lifts implements both.
tower_diagonal_lifts restricts the tower operations back to
the diagonal. We do not assume a modal discreteness axiom.

For both comparison families the result is

    diagonal_comparison_bisim :
      ComparisonDiagonalLifts -> FibBisimulation
    diagonal_comparison_from_bisim :
      FibBisimulation -> ComparisonDiagonalLifts.

Equivalently at fixed depth n, let S_n and F_n be the base and
fibre of boundary_n(n,G). For each actual bridge s2:s0~s1
of S_n, the required right operation takes a:F_n(s0) and
returns a pair

    (b : F_n(s1), w : rel F_n s2 a b),

and the left operation takes b and returns a and w.
Neither has an arbitrarily prescribed opposite n-cell witness.
All already prescribed faces of s0,s1,s2 are retained.

The improvement is a different local proof obligation and a
fixed-signature route from it to the desired theorem. This is
not evidence that the new all-depth obligation is strictly
weaker in provability, since the two implications are checked.
In particular, lifts_from_two_depths gives a simple construction
only when both the depth-n and depth-(n+1) full fillers are
already available. It must not be used as a circular induction
step. A genuinely new one-sided extension construction is
needed to inhabit ComparisonDiagonalLifts.

## 4. Concrete interpretation and regression checks

lift_presentation_examples.ny supplies an unconditional
ClosedLiftPresentation for Actual over LocalSpec, using the
previously established arbitrary bridge fillers and full
actual_bridge_eqv. The interpreter produces actual isFibrant
of these local observation packages, without any comparison
hypothesis. This rederives a consequence of their existing
Total witnesses, and serves as a regression of the new
interpreter.

The forward_lifts0 and backward_lifts0 are the actual
depth-zero lift instances using the existing arbitrary
bridge fillers, including the given comparison witness on
the prescribed side. These are not variable-index lift
sections. In addition, the two actual tower conversion
probes forward_tower_right_law and backward_tower_left_law
verify that the interpreter really computes its supplied lift
in an arbitrary bridge of tower states. The proofs are rfl.
They are not tests only on a separate projected observation
record. The other two directions are covered by the generic
interpreter laws.

An attempted example importing comparison_tower_depths to
include the depth-one regression from the historical square
fillers timed out locally while elaborating back_square_fill.
The final example uses lighter imports and checks successfully.
The previously verified squares remain unchanged; no new
depth-one regression check is claimed.

## 5. Negative conversion control

negative_fib_copy_eta.ny defines fib_copy(A,x) by forwarding
all five higher methods of the actual isFibrant A witness x,
including the recursive method value. The definition is
accepted. The proposed outer equality fib_copy_eta(A,x) with
proof rfl. is rejected by E0401, with unequal head terms and
does not equal. This is a test of judgmental eta in the
pinned compiler, not a refutation of propositional outer
eta with some other proof. It also does not refute the
interpreter construction or prove that a language extension
is needed.

## 6. Next target and research boundary

The full variable-dimensional comatch can now be bypassed
*if* the one-sided transport/lift operations are constructed.
This is a checked interpretation on the actual full comparison
fibres, not a claim that the geometry from XVIII–XXI already
inhabits those operations. Explore a one-sided extension
algorithm that uses the freedom to choose the opposite
witness; do not assume the arbitrary opposite witness is
the higher action of a chosen centre. A solution still needs
to preserve the supplied boundary and return a full bridge.
The split first-component route of XXI remains an alternative.

Independent productivity of the fixed-signature recursive
interpreter and of the earlier constructions, positivity,
consistency, and universe stratification are not established.
The unconditional specialised higher bisimulation and
universe fibrancy remain open.

## Reproduction

Use the pinned executable from fibrancy/tests:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v FILE

for closed_lift_presentation.ny, tower_lifts.ny,
diagonal_lifts.ny and lift_presentation_examples.ny (exit 0),
and negative_fib_copy_eta.ny (expected exit 1, E0401 at
fib_copy_eta). No positive test has axiom or hole diagnostics.
The existing historical source and report archives are unchanged.
