# XXXVIII-D — Relative guarded decoder and reusable boundary states

Continue XXXVIII-A–C on PR #8. This is a typed external construction
for the proposed marked presheaf signature, not an introduction rule
already implemented by Narya or a full type theory.

## 1. Free request states

Use H(X)=O x R X in E/S, D left adjoint to R and the final
coalgebra Z=product_(k>=0) R^k O of XXXVIII-B. Write its structure
as (o_Z,t_Z), and tau_Z:D Z->Z for the transpose of t_Z.
The dependent input and child base are independent of the missing
recursive value. Work in the stratified ambient universe.

Given a mono i:B->A over S and prescribed b:B->Z (for a cube,
B is the union of the prescribed faces), form

    P = coproduct_(k>=0) D^k A,
    Q = coproduct_(k>=0) D^k B.

The map u:Q->P induced by D^k i is mono, since D preserves monos
and coproducts in a presheaf slice are disjoint. As a left adjoint
D preserves coproducts. Thus tau_P:D P->P is defined by inclusion
into the next summand; likewise tau_Q. These are natural typed
child transitions, retaining the history of actual dependent inputs.
They commute with u.

Define v:Q->Z on summands by v_0=b and
v_(k+1)=tau_Z D(v_k). This is natural and satisfies
v tau_Q=tau_Z D(v). Hence o_Z v gives the actual prescribed local
answers at every finite request, not a replacement of the boundary.

Suppose nonrecursive local extension rules give o_P:P->O with

    o_P u = o_Z v.                         (1)

This is equality of external maps including every generalized
restriction. On each summand it is precisely the relative local
extension problem of XXXVIII-B/C. If O is terminal there is a
unique o_P, and (1) holds without any recursive input. Otherwise
it is substantive and may admit many solutions.

The pair o_P and the transpose of tau_P defines a coalgebra on P;
on Q use o_Z v and tau_Q. Both u:Q->P and v:Q->Z are coalgebra
morphisms by (1) and the transition equations.

## 2. Relative decoder, using existing values as exits

Form the pushout C=P +_Q Z with injections gen:P->C and
reuse:Z->C, identifying gen u=reuse v. It has a canonical
H-coalgebra: on P use H(gen) gamma_P; on Z use H(reuse) out.
These agree on Q since u,v are coalgebra morphisms. The pushout
universal property gives C->H C. No preservation of this pushout
by H is required. Since u is mono, reuse is mono; gen need not
be mono, since different prescribed states may evaluate to the
same value.

By finality there is a unique coalgebra morphism decode:C->Z.
The endomorphism decode reuse equals id_Z by finality.
For a=decode gen in_0:A->Z we therefore have

    a i = decode gen u in_0
        = decode reuse v in_0 = b.

This is exact relative preservation as an external map, without
comparing independently constructed interiors or requiring a
replacement unit.

## 3. Typed computation

The generated/reused forms obey

    observe(gen p) = o_P(p)
    child(D gen z) = gen(tau_P z)      (z : D P)
    observe(reuse x) = o_Z(x)
    child(D reuse z) = reuse(tau_Z z)  (z : D Z).

The child equations are maps out of D P and D Z, not applications
to untyped indices. D preserves the pushout, so these specify the
transition on D C and agree on D Q. The equations are natural
under residual substitutions by construction. After decoding, the
coalgebra morphism equation gives the corresponding observation
beta laws. Finite evaluation decreases remaining request length,
not the residual cube dimension. It assumes the supplied local
maps can be evaluated; it does not prove normalization of all
terms or decidable conversion. Unfolding the k-th observation gives
exactly the corresponding answer on D^k A in the product normal
form. The new content is an explicit relative guarded-state syntax
and reusable values, not a new native comparison filler.

## 4. Nonterminal calibration

relative_decoder.py implements the free state and observation
formulas for root representable y_2, terminal base, two constant
child choices, two local sides, and local values given by bit
labellings of residual vertices. The prescribed faces are x0=0
or x1=1. At stage k a state retains alpha:m+k->2 and the k previous
child choices; advancing moves one residual coordinate into the
history, retaining alpha. Restriction extends a residual
substitution by the identity on the stored marked coordinates.

At a local request evaluate alpha at every residual vertex,
leaving the k+1 marked variables unchanged. If the resulting
root substitution is on a prescribed face, return the prescribed
bit (a function of this zero-residual substitution, side and
history); otherwise return the chosen default bit. Vertex
restriction is precomposition, so this is natural: evaluating a
vertex after restriction is the same composite root map.
Every vertex of a prescribed request is prescribed. Defaults
0 and 1 give distinct extensions of identical boundary answers.
A naive reset of an entire interior request fails at alpha=(x0,0)
with unused marked variable: restrict x0 to 0 and use prescribed
bit 1. The reset yields 0 rather than 1. The crossing law is
essential even in this elementary nonterminal case.

Local execution passed 2,288 decode/observation beta checks,
17,716 child naturality checks, 35,432 local naturality checks
(including 4,872 crossings), 828 prescribed-boundary checks,
two distinct extensions and the reset failure. Bounds: root
dimension 2, residual dimensions 0..2, history lengths 0..2,
both choices, sides and defaults. Run:
    python research/checkpoints/relative_decoder.py

These finite tests exercise the free-state formulas, not a full
pushout implementation or native type checker. The unbounded
result is the preceding external argument.

## 5. Verification and next objective

Run 47656801891 passed 183/183 expected outcomes on pinned
Narya 900e3a04. Lint reported only canonical layout of the two
new modules. All 16 exact formatting hunks are applied; the
only non-whitespace token difference is the formatter removing
an optional first match-case bar. No theorem or manifest change.
The new script still requires CI lint and the combined head
requires exact-head verification.

The actual native assemble_forward_observations and
assemble_backward_observations borrow their fresh clauses from
a depth-one filler. Their longitudinal beta laws do not supply
this uniform decoder. Next specify a minimal stratified syntax
for relative guarded introduction, substitution and typed
observation reduction, and determine whether the native
fixed-signature comatch rules implement the needed fragment.
Investigate a finite-depth native calibration with actual
arbitrary prescribed faces. External finality is not a native
outer equality rule. Unconditional ComparisonDiagonalLifts,
full native interpretation, normalization, independence and
computational univalence remain open.
