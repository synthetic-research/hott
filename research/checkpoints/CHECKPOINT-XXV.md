# Checkpoint XXV — fixed-opposite relative witness transport and its generic obstruction

## Scope and evidence

Continue the existing research/one-sided-lifts branch after XXIV.
Standard CI run 47557500916 passed 109/109 registered cases at PR
head bcbe3b5. The downloaded verification report records the clean
merge tree 8006cff0e797b3e6fdf663e10f9677f87a5072b675c287c3d32c36d889251650.
The six new source modules in this checkpoint were formatted and
checked together locally using pinned Narya 900e3a04, binary SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
All six final Git blob hashes match the checked bytes. The manifest
now registers 115 cases, for independent standard CI.

The result is a constructive reduction of the section algorithm to
ordinary lifts plus a restricted relative-witness transport, and an
explicit internal obstruction to obtaining that operation generically
from ordinary lifts. Neither the specialised uniform transport nor
ComparisonDiagonalLifts is constructed.

## 1. The actual operation needed by section lifting

In boundary/relative_rebase.ny, fix a state s and value b of a family G.
RightBoundary G s b consists of a source state, an edge to s, and
a source value. RightRelative G s b is the actual dependent bridge
family on that base, with the target state and witness both fixed.
LeftBoundary and LeftRelative are dual.

FixedRebase asks for the ordinary left lift along a bridge p:r~t
of either restricted boundary base, returning a relative witness at r
and its higher bridge to the supplied witness at t. A full ordinary
lift operation on boundary_family G supplies this by restricting the
base along the fixed-endpoint map.

However, the section algorithm needs only FixedTransport, the
weaker operation returning the relative witness at r given one at t.
It does not consume the higher bridge of this transported witness,
nor does it require a law identifying the operation at reflexivity.
FixedRebase supplies FixedTransport by first projection. A complete
relative filler at depth one also supplies it, simply choosing the
witness at r; that construction ignores the witness at t and makes
no transport computation-law claim.

For a source section f, choose v from Total of the complete
related-input slice over b, and use ordinary pointwise right lifts
at v to select g(b) together with a relative witness. For an actual
related input u, obtain p:u~v from the Total witness. The map k
from that slice into RightBoundary holds the chosen target state
and g(b) fixed. The higher action rel k p is the actual bridge of
relative boundary states. FixedTransport now supplies the witness
at k(u), with exactly f(u.fst) and g(b) as prescribed endpoints.
The higher lambda is the complete section bridge. The left extension
is dual. No full pointwise output fibrancy or outer-contractibility
of the input slice is assumed.

## 2. Specialisation to the actual comparison Step packages

comparison/forward_step_rebase.ny uses XXIII's exact representation
of the full forward Step and XXIV's unconditional Total of its input
slices. The two local Actual packages have unconditional lifts.
The child section is extended by section_right_inner/section_left_inner,
with ordinary comparison LiftOps at depth n and FixedTransport of
boundary_n(n,ForwardFamily) as inputs. Full representation pullback
preserves the prescribed Step witness.

boundary/split_rebase.ny first converts the given split section
to a section of actual pointwise G fibres using the inverse
representation. It extends that section by the same transport
algorithm, using Total of the complete slices of the fibrant input
family. The actual higher action of the full pointwise equivalence
converts the bridge to one of dependent pairs. Correct the prescribed
endpoint pointwise using the inverse law, reconstruct the freely
chosen split endpoint, correct that endpoint pointwise, then use
the full boundary-shape reconstruction of XXIV. No function
extensionality or outer equality of the whole section is assumed.

comparison/backward_step_rebase.ny applies this to the actual reverse
Step using the representation carrying fibrancy of its packed
domains. Thus both projected Step lift algorithms are uniform in
the internal dimension and no longer require full pointwise
comparison-fibre fibrancy.

tests/fixed_transport_probes.ny checks the two chosen-section
computation laws by reflexivity at arbitrary bridges of SectionShape.
It also constructs unconditional LiftOps of both projected Step
families at depth zero from the already established canonical and
back_canonical comparison bridge fillers and ordinary depth-zero
lifts. These are actual arbitrary-state Step lift instances, not
only unit-input examples. The source import closure of these probes
does not use the historical square fillers. This is a check of the
new algorithm, not a newly proved full comparison square or a
successor construction at arbitrary depth.

## 3. Why ordinary lifts alone cannot supply generic fixed transport

obstructions/fixed_transport_obstruction.ny defines WeakFib, retaining
the four higher transport/lift methods of isFibrant but omitting
the recursive id method. WeakState is a type with such a witness.
WeakFamily has base WeakState and fibre the underlying type.
weak_lifts is an explicit inhabitant of LiftOps of this family,
obtained by taking the two transport/lift pairs of the actual
higher WeakFib witness. In particular these are functions with
their higher parametric actions, not a set of independent choices
at individual edges.

### First obstruction: full restricted lift

Over Unit vertices take three edges with relation Gel Unit Unit
(constant Dim) and one degenerate Unit edge. On their square
define a fresh field OK(p,v) that is inhabited when either of the
two selected edge labels p and v is zero, and Empty otherwise.
The weak fibrancy square has all twelve required clauses: the
ordinary present-axis transports and lifts choose compatible
edge labels, and the four fresh clauses are identity/degeneracy
in the new axis. The permutation of the square makes the right
endpoint state and witness degenerate in the fixed-boundary
base. Prescribe the nonzero labels on the source edge and on the
relative witness at t. Every putative full relative lift contains
a square whose OK field is Empty, independently of the chosen
relative witness at r.

no_fixed_rebase derives Empty from FixedRebase WeakFamily.

### Second obstruction: transport of the witness alone

Take Dim vertices with weak fibrancy by the identity transports.
Star(a,b) is Unit when either a or b is zero, and Empty otherwise.
StarRel is its Gel relation; both one-sided lifts exist by
choosing zero at the opposite end. AllRel is the all-related
Gel relation. Construct a square of StarRel, StarRel, AllRel,
and degenerate Dim, with a Unit-valued fresh field. Its
weak fibrancy is given by the actual twelve higher clauses.

In RightBoundary fix the target value to suc zero. At the
bad state the source is suc zero and the relative type is
StarRel(suc zero,suc zero); at the good state the source is zero
and its relative type is StarRel(zero,suc zero), with an explicit
witness. There is an actual bridge of fixed-right boundary states,
using AllRel for the source variation and the correctly exchanged
square of weak fibrancy states. The fixed target state and value
remain unchanged.

A putative transport from good to bad returns a witness of
StarRel(suc zero,suc zero); its ungel field inhabits Empty.
no_transport_only is the explicit derivation; no_fixed_transport
applies it to the right method of FixedTransport WeakFamily.

This refutes the generic implication from ordinary two-way
LiftOps to FixedTransport, and not merely the stronger request
for a higher square. It does NOT refute the specialised forward
or reverse comparison families. It also does not establish that
the counterexample bridge arises as rel k p from a Total input
slice. That narrower hypothesis of the actual section algorithm
is therefore an important possibility, not a ruled-out case.
The first example was retained because it separately isolates
the full-lift requirement; the second refutes the weaker operation.

During development a hole was used in an uncommitted square
type probe to inspect the higher boundary context. The final
obstruction uses explicit fields with the correct sym and
leading-axis degeneracy, and no holes. Both internal
refutations are positive source cases, not expected compiler
rejections.

## 4. Independent metatheory diagnostic

The pinned compiler's acceptance of a definition is not a
certificate of termination or productivity. The Narya manual
[Mutual definitions](https://narya.readthedocs.io/en/latest/mutual-definitions.html)
explicitly notes that positivity, termination and productivity
checkers are not yet implemented.

An isolated, self-contained temporary file (not imported by any
mathematical source, not in the manifest) contained:

    def Empty : Type ≔ data []
    def unchecked : Empty ≔ unchecked

The pinned executable accepted both declarations with exit 0.
A separate temporary file contained:

    def Nat : Type ≔ data [zero. | suc. (n : Nat)]
    def spin : Nat ≔ spin
    echo spin

With a four-second wall-clock bound, the compiler defined Nat
and spin, then timed out (exit 124) when asked to echo spin.
The timeout is an operational observation, not a general
undecidability or nontermination proof. The explicit direct
self-recursion is not a terminating proof of Empty. Neither
file was added to the repository, and neither declaration is
used by any theorem here.

Reproduce with a fresh temporary directory and the exact pinned
compiler in parametric source-only mode. Use a timeout for the
second example and remove the temporary directory afterwards.
These diagnostics confirm a previously acknowledged trust
boundary, rather than discover a new upstream bug or refute
our guarded constructions. A separate proof of termination
and productivity, positivity, and a justified universe discipline
are still necessary for a trusted theorem prover. In particular
the phrase "no axiom or hole diagnostics" alone cannot justify
a consistency claim. The six new modules contain no unchecked
self-recursive declarations; their proof bodies use earlier
constructions, whose independent metatheory remains open.

For provenance, the pinned upstream
[test/black/hct-hott.t/fibrant_types.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/fibrant_types.ny)
already contains dependent sum and Pi fibrancy constructions.
XXIV's fixed-signature implementation and application to our
actual comparison Step inputs should not be presented as the
first dependent-function fibrancy result.

## 5. Next mathematical target

Do not attempt to prove generic FixedTransport from LiftOps:
the second obstruction explicitly rules it out. The precise
remaining useful operation is transport on the specific
fixed-opposite bridges induced by the actual Total comparison
input slices and the supplied comparison witnesses. Exploit
FibIso's pointwise equality and recursive comparison structure,
or find a counterexample on that narrower class.

The current FixedTransport interface is sufficient but asks
for arbitrary fixed-boundary bridges, more than the section
algorithm necessarily needs. Supplying it from a full
next-depth filler would be circular as a successor proof.
The full unprojected higher-codata assembly is also unresolved.
No unconditional ComparisonDiagonalLifts, specialised higher
bisimulation or universe fibrancy is claimed.

## Reproduce the positive source checks

From fibrancy/ with pinned Narya:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/relative_rebase.ny boundary/split_rebase.ny comparison/forward_step_rebase.ny comparison/backward_step_rebase.ny obstructions/fixed_transport_obstruction.ny tests/fixed_transport_probes.ny

The final combined command exited zero. The six files are
registered as positive source cases, and no earlier source
or historical report is changed.
