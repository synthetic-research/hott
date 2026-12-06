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


## 6. XXXVIII-E — restricted introduction and native bridge calibration

### A minimal external rule, with its checking obligations

Fix a stratified signature (S,I_R,I_L,I_C,c,T_R,T_L) as above.
The state context A, its face subobject B, and the given boundary
term b:B->Z are inputs. A relative introduction can be specified
by the following typed data, rather than a conclusion of the form
"there exists a native filler":

    i:B -> A       mono
    b:B -> Z
    P = sum_k D^k A, Q = sum_k D^k B
    o:P -> O       natural local answers
    o u = o_Z v    local restriction/crossing condition
    -----------------------------------------------
    decode_rel(i,b,o): A -> Z

The conclusion has a boundary computation
decode_rel(i,b,o) i = b, and finite observation computation
at stage k given by o restricted to D^k A. One can alternatively
expose gen and reuse and the one-step child shift of sections 1–3.
This is an introduction rule for the EXTERNAL final-object
representation, not yet an inference rule for arbitrary native
codata. The local restriction condition is equality in the
specified nonrecursive local family, not an equality between
completed recursive witnesses. In the terminal comparison
interpretation it is automatic; nonterminal examples require it.

Substitution: for h:A'->A take the pullback B' of i, with induced
h_B:B'->B and boundary b'=b h_B. For each k use the map
D^k h on generated states to restrict o, and use the map D^k h_B
on prescribed states. The child shifts commute with these maps by
functoriality of D. The boundary evaluator v' equals v on these
restricted requests by induction on k. Thus the new local
restriction equation follows from the old one. The resulting
decoded term is decode_rel(i,b,o) h: both have the same finite
observations, by naturality of the product representation.
This is a substitution law of the external introduction, not an
assumed native definitional equality. In particular we have not
used D preserving arbitrary pullbacks; the square of boundary
request maps commutes, which is sufficient for this law.

The rule can be made effective on a specified finite grammar of
states and local operations if local term evaluation terminates and
the local typing and restriction laws are mechanically justified.
Merely admitting arbitrary functions o and checking the displayed
equation by semantic equality would not give a decidable checker.
Keep the beta computation on finite requests separate from
conversion of completed higher terms. A candidate kernel must
specify the local language, how it checks crossing laws, and its
own judgemental conversion. No claim of normalisation, canonicity,
or a complete calculus follows from this rule.

### Native calibration on a deliberately nonterminal signature

New relative_marked_decoder.ny defines MarkedDecoder with a
one-dimensional Type-valued label and a recursive child.
The proposed relative_marked_decode takes arbitrary native
endpoints x,y, an independently supplied present label A and
an existing child z. Its result is typed Br MarkedDecoder x y.
The present methods return A and z. The fresh label is the Gel
of the actual labels of the two higher endpoint cells, with Unit
as its relation; the fresh child is a recursive generated bridge
between their actual children. Its present inputs at the fresh
step are the corresponding lower face A.0,z.0. Thus the recursive
call is in the fresh child copattern, not a transport of an
already produced result, and the supplied endpoints are not
replaced by chosen canonical ones.

The six expected-accept probes test present label and child
reuse at the bridge itself, both present methods under an
arbitrary nondegenerate higher action, and the fresh label
and recursive child equations under that action. The native
syntax and conversions are candidate statements pending pinned
compiler verification. The Type-valued label is intentionally
nonterminal: this example cannot appeal to local comparison
contractibility or general outer uniqueness. The use of Gel
exercises a particular always-available local relation on
arbitrary type-valued endpoint labels. It is not an extension
theorem for arbitrary local types or signatures.

This is only a fixed one-dimensional native comatch with arbitrary
endpoints. Its higher action on supplied parameters is NOT a
construction at an arbitrary prescribed square boundary, much
less at a variable internal dimension. It does not implement
the pushout quotient as a native datatype, encode all dependent
comparison tuples, or identify arbitrary native values with final
coalgebra observations. If the probe succeeds, it calibrates the
local guarded generate/reuse mechanism; the variable-dimensional
decoder and boundary substitution remain the main research gap.

### Verification

Run 47657504204 at 4eeab305 passed 183/183 expected outcomes
and canonical Narya formatting (0 of 172 violations). Ruff
reported two layout hunks in relative_decoder.py; apply the exact
formatter changes only. This commit registers one new positive
native module (184 total); all previous expectations unchanged.
No new axiom or proof hole. Exact-head verification is pending.


## 7. XXXVIII-F — actual prescribed squares and the dimensional compiler

Run 47657929957 at 6e10ac86 accepted all 184 registered outcomes,
including relative_marked_decode and all six beta probes. Lint
reported only four layout hunks in that module; apply them
exactly, with a whitespace-only check.

The new native relative_marked_square.ny takes an arbitrary
compatible square boundary u=x02, v=x12, w=x20, t=x21 with all
four corners explicit. None is constrained to be a decoder
output. Following the numerical higher field rules in Narya's
documentation, label.1 has type Br Type (w.label) (t.label);
label.2 has type Br Type (u.label) (v.label), and analogously
the child fields. In relative_marked_square_fill the present
labels use Gel over these actual types and the present children
call the verified bridge decoder between actual child faces.
The fresh label uses an intrinsically two-dimensional record
with a Unit field over its prescribed boundary of types. The
fresh child recursively calls the same square constructor on
the actual fresh children of all four higher edge arguments:
u.2.child.2, v.2.child.2, w.2.child.2, t.2.child.2, with
corners xij.2.child. The separate seed z has no required
relation to these child faces; it is used at the depth-zero
reuse position, not substituted for any prescribed face.

relative_marked_square_reuse has the same actual arbitrary
four-edge boundary, but all four present fields (two label
bridges, two child bridges) are now supplied as independent
inputs at their *dependent* types. The fresh child calls
relative_marked_square_fill on the same actual projected
boundary. Four beta probes require exact recovery of the
supplied present fields. This is a candidate for a complete
square with independent present reuse, not merely a higher
action of the bridge constructor. Pinned CI is required.
The fresh local choice is special to the Type-valued label;
this is not a solution for arbitrary local families.

### A syntax-directed dimensional compilation scheme

This suggests a precise metalevel recursion for the small
signature M=MarkedDecoder with label.p:Type and child.p:M.
It is a different question from evaluating a finite request.
Fix an external dimension n and an arbitrary compatible full
boundary of an n-cell of M, plus a reusable zero-dimensional
seed. Generate a comatch as follows.

* n=0: for the label fresh field choose Unit; for the child
  fresh field return the seed at its lower face. Alternatively
  choose the seed itself as the entire output; this is the
  base case used by the scheme below.
* For n>=1, for each present axis i generate a label.i clause
  with a canonical (n-1)-dimensional record type over the
  actual projected boundary of types, having a single Unit
  field (Unit itself at n=1).
* For each present axis i generate a child.i clause by invoking
  the lower-dimensional decoder on the boundary obtained by
  projecting the same axis's child field on the incident faces
  and retaining the seed. At n=1 this just reuses the seed.
* The fresh label.p clause is the n-dimensional canonical
  record over the actual fresh projected boundary in the
  degenerated parameter context. Give its Unit field.
* The fresh child.p clause calls the same n-dimensional
  decoder on the boundary formed from the actual fresh child
  of every face in the degenerated context, with seed.0.
  This is guarded corecursion, not recursive elaboration at
  a larger dimension.

The boundary projections are typed by the higher-field rule:
on any surviving face the projected field restricts to the
corresponding face field; fresh fields of degenerated data
are selected on the newly added axis. Thus the present child
calls have precisely the projected (n-1)-boundary, and
the fresh call has an n-boundary made of actual children.
In a calculus admitting canonical higher records over
arbitrary prescribed type boundaries and these comatch
projection rules, induction on the external dimension
checks the present clauses and the canonical label clauses;
the fresh recursive call has the declared result type and
is guarded. The same lower-dimensional scheme can be
parameterised by explicitly supplied present fields for
the outermost call, as in the reuse probe.

This is a metalevel *schema*, conditional on those typing
and guardedness rules in every dimension. It generates
2(n+1) clauses per decoder, with a boundary of 3^n-1 cells
(including all lower faces), and only finitely many definitions
to reach any fixed n. Evaluation of finitely many observation
steps can use the guarded child clauses without expanding
an infinite tree. This is not a new judgmental equality
principle, a proof of global productivity or decidable
conversion, or a verified implementation of the schema for
all n. In particular a host-language loop generating these
comatches is not the native term (n:Dim)->FillAt n M.
At a neutral internal index Narya does not expose the required
comatch signature. A dimension-indexed eliminator or an
independent syntax rule is still needed to cross that gap.

The Type-labelled example isolates the distinction from the
actual comparison signature. There the local clauses must
return the complete dependent transport/lift and comparison
codes, the child state changes according to the actual input
grids and inverse-image paths, and the two comatches must
agree on the dependent first witness. No theorem for that
signature follows merely from the small schema. Its value
is to locate the next design problem: a uniform typed
clause-indexed introduction whose coverage and computation
can be checked without constructing a native type from an
unknown index, and whose boundary conversion is justified
rather than assumed. The checked mixed-request evaluator
can supply local answers, but is not such an introduction.

Syntax references (consulted 2026-12-06):
- https://narya.readthedocs.io/en/latest/higher-types.html
  (higher field axes and fresh comatch context).
- https://narya.readthedocs.io/en/latest/observational.html
  (square boundary ordering and higher instantiation).
- https://narya.readthedocs.io/en/latest/parametricity.html
  (canonical higher record introduction and Gel).
The scheme is our own application of these rules, not a
theorem stated in the documentation. One new positive
module registered, 185 total; no old expected outcome,
axiom or proof hole changed. Verification pending.


## 8. XXXVIII-G — internal clause-indexed interface

The preceding schema generates a fixed number of copatterns at each
external dimension. Here we instead internalise the *indexing and
typing of those clauses*, without attempting a comatch at a neutral
index. This is a smaller construction than a native assembler.

Define ClauseAxis(n) inductively: at zero it has no constructor;
at suc n it has outer(n) and inner(n,i) for i:ClauseAxis(n).
By induction on n there are exactly n possible constructor
indices at each closed numeral n, enumerated by clause_axis_number
as 0,...,n-1. This is a syntactic constructor-count argument, not a
canonicity theorem for all closed terms of the full calculus.
ClauseMark(n) consists of fresh(n) and, when n=suc k, present(k,i)
for i:ClauseAxis(suc k). Its residual dimension is n for fresh
and k for present. Unlike the earlier saturating Dim selector,
the typed present indices cannot denote an axis outside the
declared dimension.

For each arbitrary prescribed boundary r at dimension n, define
clause_cell by a match on the *index*: fresh degenerates the entire
state; present uses the actual axis permutation and present_cell.
clause_actual_cell is the corresponding extraction on an existing
interior. The parameter type is the complete DirectFreshParam at
the residual dimension, and clause_base/value apply the existing
decorated map through direct_interchange. Thus both result types
and actual evaluation use the same base, and do not require
unfolding a native codata type at an unknown dimension.

For a complete local observation map l, ClauseLocalTable is a
dependent function of the mark and its compatible input grid.
Its result is the full dependent local tuple fibre at the
residual boundary. canonical_clause_table uses the existing
boundary contraction to compute every slot without an interior
witness. actual_clause_table evaluates a supplied witness, and
clause_table_agrees compares the two at every actual input.
This is pointwise outer equality, not definitional equality,
function extensionality, or a left inverse to an observation
map. Four actual comparison tables instantiate the interface.

For child clauses the result is a TowerBase G with the residual
dimension and actual projected state. clause_child_actual evaluates
an existing native witness; clause_present_child constructs that
value using only a depth-n filler for a present clause at depth
suc n. In particular it does not assume a filler at the current
dimension. For a fresh clause the child state can be computed but
its native value still requires guarded introduction at the same
dimension. The two base beta probes show agreement with the
prior outermost/fresh request steps.

### What the indexed interface does and does not compile

The finite field index is now internal, and complete input grids
and result boundaries are typed at that index. A one-step program
can return a local tuple or transition to a new typed child state.
Finite execution can be fuelled by a request schedule, not the
dimension. Extending schedules to these bounded arbitrary axes is
the next evaluator task; this module does not replace RequestPlan.

The local table alone does not specify a native codata value.
There is no conversion from a function of ClauseMark to a native
variable-dimensional comatch in this module. Coverage of the
finite index type is not the same as proof of compatibility of
all clauses under every higher substitution. In particular the
present child supplied by a lower-dimensional filler uses a
seed for the selected axis; its recursive higher actions must
agree with any intended native decoder. The canonical tuple's
pointwise outer path is not sufficient to assert those
judgemental beta laws.

A possible independent syntax must therefore separate
(1) dimension-indexed requests and typed result states,
(2) local answer rules with a crossing condition on all generalized
restrictions, and (3) a genuinely guarded introduction whose
observation computation exposes the selected typed slot.
The external relative guarded decoder proves an interpretation
for (3) in the proposed final object given (2), not a native
decoder or arbitrary term conversion algorithm. A restricted
computational calculus should implement these rules before
attempting to identify its output with native Narya values.

Narya indexed datatype and matching syntax:
https://narya.readthedocs.io/en/latest/data-types.html
The constructor-count and clause interface above are our own
construction; they are not a result from the documentation.

One new expected-accept module, 186 registered cases; all prior
expectations preserved. Pinned compiler verification required.
No new axiom, native introduction rule or proof hole.

### XXXVIII-F verification update

Run 47658420273 at 068d9639 passed all 185 expected mathematical
outcomes, including the arbitrary-square constructors and four reuse
probes. Lint reported only canonical Narya layout in the square module
(11 exact whitespace-only hunks, now applied). XXXVIII-G still awaits
verification at the combined head.


## 9. XXXVIII-H — finite guarded clause machine

The new guarded_clause_machine.ny is an internal candidate
implementation of a restricted operational language, not yet
an introduction rule for native higher codata. Its state is
s:TowerBase G (actual dimension and prescribed boundary).
The syntax has two constructors:
    generate_s : ClauseMachine G s
    reuse_s(w) : ClauseMachine G s  (w : TowerFibre G s).
In particular generate_s has no hidden native witness; it
is not a term of TowerFibre. The only local observations
currently supported are the complete comparison tuple maps
with their supplied contractions.

A request has child fuel k. At zero it consists of a bounded
mark at s.n and its complete dependent local input. At successor
it consists of a bounded mark, complete child parameter grid,
and a request of fuel k-1 at the actual child state. This is
MachineRequest, a recursively defined dependent sum; no
separate dimension schedule or equality cast is needed. The
terminal result state machine_end is computed from the request
alone. Each mark may be any valid present axis or fresh.
In particular a fresh child can occur arbitrarily often
at dimension zero. The parameter of each next request is
typed at the state computed from the previous one, not
independently chosen at the original boundary.

### Typed operational rules

Write c(s,i,p) for clause_child_state with the chosen actual
child map and v(s,i,p,w) for clause_child_actual. The rules
for one child request are

    child(generate_s,i,p) -> generate_c(s,i,p)
    child(reuse_s(w),i,p) -> reuse_c(s,i,p)(v(s,i,p,w)).

For a terminal local request write L(s,i,p) for the actual
complete dependent local tuple fibre. Then

    observe(generate_s,i,p) -> centre(L(s,i,p))
    observe(reuse_s(w),i,p) -> actual_local(s,i,p,w).

The target type of child is ClauseMachine G c(s,i,p)
in both cases. The target type of observe is L(s,i,p),
independent of mode. The native definitions machine_child
and machine_local implement these eliminations by matching
the mode, not by inspecting an unknown native comatch.
The two child computation probes require reflexivity at
the actual dependent output state.

For a complete request, machine_run recursively consumes
fuel and produces a value of TowerFibre LocalTupleFamily
at machine_end. At each successor the only recursive
evaluation is on the remaining request; a fresh transition
does not require the cube dimension to decrease. This
gives a termination argument for the *request interpreter*
assuming the primitive finite state operations and local
answer evaluation terminate. It is not normalization of
the full host type theory. For closed constructor-mode
states and supplied deterministic primitive operations
there is exactly one applicable rule at each step; no
search over observational equality is used.

machine_run_agrees is a stronger native candidate than
checking a single local tuple: by induction on k it compares
the reused execution with the generated one for every
well-typed request, including arbitrary bounded-axis
histories and complete child grids. The successor case
uses the actual native child of w at c(s,i,p), not a chosen
canonical child. The zero case is clause_table_agrees.
The conclusion is an outer path in the terminal tuple
fibre, not a path between the machine states, not equality
of request functions, and not observational extensionality.
Four actual forward/backward local maps instantiate generated
execution without supplying an interior or a lower-depth
filler.

### Relative preservation and the missing rule

The above machine preserves the type of every transition:
s retains its supplied boundary and the next state c is
computed from its actual projected faces and the complete
parameter grid. It is not a proof that generated and
reused executions satisfy judgemental boundary conversion.
The external relative introduction of sections 1--6 needs
the crossing premise on generalized restrictions. In the
machine, pointwise paths of local tuples cannot replace
that premise by judgemental equality, or make generate_s
convertible to reuse_s(w). The native higher action of
the machine datatype, and its restriction to a prescribed
face, have not been related to the external pushout C.

Thus an independent syntax can expose an observation-only
type at each prescribed boundary, with generated/reused
forms and the four reductions above. An interpretation of
this syntax by the external relative decoder is available
only after providing the natural local answer maps and
crossing equations at all generalized contexts. This
finite request interpreter does not by itself prove that
condition for all external requests. It is not a complete
new kernel or a model of general dependent elimination.

The decisive remaining obligation is a realization map
from an appropriately relative and substitution-compatible
program into the native TowerFibre, or a replacement theory
in which that program type itself is the intended higher
object. A realization cannot be obtained by invoking
machine_run_agrees as an equality of interiors. A rule
which simply maps every generate_s to TowerFibre would
amount to assuming AllFillers for this G. The next
investigation should test the actual face-restriction
computations for the typed program and give a decidable
grammar of local crossing certificates, before any such
realization rule is proposed.

One new expected-accept module, 187 registered cases;
all previous expectations unchanged. Pinned compiler
verification required. No new axiom or proof hole.


## 10. XXXVIII-I — prescribed face computation and crossing normal forms

### Native explicit face operation

The observation-only machine of section 9 does not have the
right boundary reduction merely by virtue of being an indexed
datatype. The higher action of its generate constructor is
not a reuse constructor. Consequently do not use that action
as the intended face restriction of a generated higher object.

Define an explicit restriction operation on the machine:
for a positive-dimensional state r and a bounded axis i,
permute the prescribed boundary by present_axis_in, and
choose either endpoint s_e with its actual witness z_e.
Both generated and reused states restrict to reuse(z_e).
No missing interior is inspected and no chosen canonical
witness substitutes for the prescribed one. This computes
a lower-dimensional machine state at the exact selected
boundary. machine_face_modes_agree is a reflexivity probe
for this fact; it is not a general outer equality of modes.

A fresh child request leaves dimension unchanged. Its
outer residual faces can be computed by restricting the
complete parameter grid to p.fst or p.snd.fst. The first
new crossing test compares the *base* of the selected face
of the child state with the child base computed on that
face. The second compares the *prescribed witness* of
that child face with actual evaluation on the corresponding
input face witness. These are for arbitrary decorated
family maps G->H in the precise existing interface, not
just the comparison families. They are proposed judgemental
computations tested by rfl, not consequences of local
contractibility. Their intended derivation is the one-step
unfolding of direct_interchange and dec_apply_n at suc n:
both maps take the supplied endpoint of the entire fresh
cell and of its decorated parameter grid.

Finally machine_fresh_low_crossing and its high counterpart
test equality of the two resulting machine states for
arbitrary machine x: restrict after taking a fresh child,
or restrict first and take the fresh child with the
restricted parameter. Both must reduce to reuse of the
same actual native child of the prescribed face, rather
than merely to equal terminal tuples. The outer face
operation uses r.s0/r.s1 directly: at neutral n the
implementation of present_axis_in n zero is not assumed
judgementally the identity.

These are candidate native probes in guarded_machine_faces.ny.
They require pinned CI. They cover an arbitrary internal
residual dimension, the outer residual axis, both endpoints
and a fresh child transition. They do not cover a present
child transition, a fresh request restricted along arbitrary
inner axes, permutations, degeneracies, iterated face
intersections, or all generalized requests. The external
decoder and this native machine are still different objects.

### External normal forms for the relative state quotient

The relative pushout of section 2 has a useful elementary
normal form. Work componentwise in the presheaf slice.
For u:Q->P mono and v:Q->Z, a point of C=P+_Q Z can be
represented uniquely as either
    gen(p), p not in image(u)
or
    reuse(z), z in Z.
Indeed the pushout identifies precisely each u(q) with
v(q); injectivity of u makes the representative q unique
for each point in the image. Distinct Z points are never
identified. No decision procedure for equality of Z is
obtained: reuse keeps the actual value. A generated point
can restrict to a boundary point; in that case restriction
must switch to reuse(v(q')) for the unique q' at the new
context. Reused points restrict by the original restriction
of Z. Identity and composition hold because membership of
the subpresheaf is restriction-stable, u is natural and v
is natural. This is a typed pointwise description of the
pushout, not a native datatype with these restriction laws.

For the free request states P=sum D^k A, Q=sum D^k B of
section 1, D in fact preserves pullbacks, although the
earlier substitution proof did not need that stronger fact.
j^* preserves limits pointwise, q_C^* preserves pullbacks,
and Sigma_c is postcomposition: pullbacks of arrows in
E/I_C are the same underlying pullbacks in E/S, with their
induced base maps. Thus D^k preserves pullbacks. Coproduct
along the same length index preserves these pullback
squares, since the summands are disjoint and stable.
For a substituted context h:A'->A and pulled-back B',
membership of a free request in the prescribed subobject
is exactly membership of its image in Q. The normal-form
case distinction therefore commutes with context
substitution (using the corresponding boundary evaluator).
For a representable and finite face union the membership
test is decidable on the initial cube substitution
(XXXVIII-C), and the unique preimage is recovered by
factoring through that face union as a subobject. If
several faces apply they represent the same point of B,
not distinct tagged exits. This makes the gen-to-reuse
switch a concrete operation on request states; it does not
decide equality of reused mathematical values.

### Local crossing certificate obligations

In the binary semicartesian cube category every substitution
is generated by insertion of constants (faces), omission
of input variables (degeneracies), and permutations:
remove the constant output positions, project onto the
distinct surviving variables in their output order, and
insert those constants again. For a natural prescribed
answer on B and a candidate interior answer, the
restriction equations for these generators imply the
equations for every composite. At each step the answer
in the new context is selected by its boundary membership.
After the first crossing the remaining steps are within B,
so only prescribed-answer naturality is needed. This is
a reduction of the shapes of equations, not a finite
decision procedure for arbitrary answer functions. There
are unbounded contexts and dependent input grids; to
obtain decidable checking, a restricted local language
must give structurally recursive proof certificates for
those generator equations, or finite data from which
they follow.

For terminal local families the crossing equation is
forced as an equality of semantic maps. The native
probes above are instead testing a specific judgemental
crossing computation for the *actual* dependent child
state and prescribed witness. That is a more useful
calibration than asserting equality of two completed
interiors. Do not infer general judgemental naturality
from terminal semantic fibres.

### Verification and limits

At the preceding head 9eb5d0f5, run 47659230953 lint reported
canonical layouts for indexed_observation_clauses.ny and
guarded_clause_machine.ny, but required formatting changes.
Apply exact formatter hunks with a token-preservation
check. The mathematical check job was still running when
this increment was prepared. One new positive module,
188 expected outcomes; no old expectation changed.
No new native axiom or hole. Exact-head verification
required. Native realization, full substitution and
computational univalence remain open.


## 11. XXXVIII-J — residual crossing and adjacent face intersection

Run 47659816372 at 68955c78 passed all 188 registered mathematical
outcomes, including the six fresh crossing rfl probes. Lint was
still running at initial inspection.

### General marked-cell restriction

A useful abstraction is not specific to fresh degeneracy.
Let x:Cell((boundary_n (suc n) G).base) be ANY complete
marked base cell, and p its DirectFreshParam. Define x_e
by restricting all three parts of x (lo, hi, mid) to their
outer residual face e. The actual complete fibre over x_e
is already given by (x.lo.z_e, (x.hi.z_e, x.mid.z_e)).
This is prescribed data from x itself, not the interior
of x or an independently chosen lower-dimensional filler.

The candidate generic rfl laws in guarded_present_crossings.ny
say that the outer residual face of direct_fresh_param_boundary
on x,p has precisely the base of the lower-dimensional
evaluation on x_e,p_e, and that its prescribed witness is
the actual evaluation of the complete fibre above. The
parameter p_e is the corresponding endpoint of p. These
are independent of the existence of a missing complete
witness over x. They specialize to fresh degeneracy but
also to any selected present cell via clause_cell. The
two present_clause_*_crossing probes instantiate the witness
equations for an arbitrary bounded present index at dimension
suc(suc n). The residual dimension is suc n, and its
outer residual face has dimension n. No local contraction
or equality of whole completed interiors is required.

The present statement is deliberately in the coordinate
system AFTER moving the marked axis to the outside. It
does not yet identify the corresponding selected axis on
the original restricted cube for every permutation.
In particular, a substitution fixing the marked variable
itself is not a residual substitution beta+id; the
present slot has disappeared and there is no general
law identifying a present field with a fresh field.
Do not demand that invalid commuting square.

present_outer_identity checks the existing saturating
selector at zero by case analysis on the dimension; both
cases should reduce to identity. This is an equality of
explicit maps, not judgemental identity at a neutral n
or function extensionality.

### Actual adjacent face intersections

The four machine_intersection probes take an arbitrary
boundary r at dimension suc(suc n). Restrict its outer
face a and then the outer face b of that face; alternatively
swap the two adjacent axes and restrict b then a.
Both resulting states must be judgementally reuse of the
same supplied intersection witness r.s_a.z_b. The base
is r.s_a.s_b, so these are typed rfl tests at arbitrary
residual n. No native interior is supplied or generated.
This checks the actual intersection data, not just
equality of terminal observations. It is a local cubical
face identity, not all permutation/degeneracy relations.

### Towards a substitution calculus

An external substitution on a request is represented
by a tuple of constants and distinct variables, not a
word of face/permutation generators. Composition is literal
tuple substitution. The residual-mark factorisation of
XXXVIII-C transports a selected partial injection and
the residual substitution; the marked image J is fixed
under residual restriction. For a finite face union, the
normal form of XXXVIII-I dispatches to reuse if this tuple
lands on a prescribed face, using the common subobject
point if multiple faces apply. Thus there is no need for
a search over possible face decompositions or equality
of complete recursive objects in this external syntax.
Canonical tuple composition provides decidable equality
of cube substitutions, not equality of their semantic
action on arbitrary terms.

The new native probes test the residual-face and
adjacent-intersection fragment of this scheme. Extending
the coordinate correspondence to every bounded axis,
proving permutation and degeneracy laws, and checking
the higher action of a relative program are separate
obligations. The generated machine still lacks a
native realization; merely adding a restriction
operation does not make its datatype the final
coalgebra or an interpretation of native higher codata.

One new expected-accept module, 189 outcomes; no changed
expectations or new axioms/holes. Pinned CI required.

Verification update: preceding lint reported seven layout hunks in
 guarded_machine_faces.ny. Applied exactly; the sole non-whitespace
change is removal of the optional first match-case bar. XXXVIII-J
awaits exact-head verification.
