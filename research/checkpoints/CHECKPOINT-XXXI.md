# Checkpoint XXXI — prescribed-bridge extension and a lower-depth obstruction

## Result and research boundary

This checkpoint begins a new branch from main after the owner merged #5
(91c0620cd81862f920e9453c3bc754f7d9d17a61de1f326d505f3150ea7bae6d).
The naming review is left to the owner; no existing mathematical
definitions or names are changed.

The objective is ordinary one-sided extension over a prescribed base
bridge, not extension with both endpoints prescribed. One can choose
the other endpoint, but cannot change the base bridge. This distinction
is decisive in the new obstruction. We establish a new section-lifting
mechanism using local endpoint replacement, and a genuine internal
counterexample to the generic successor step even with the opposite
endpoint free. No specialised higher bisimulation theorem is claimed.

## 1. A seed at the actual prescribed bridge

In boundary/prescribed_bridge.ny, FixedEndpointReplacement(G) contains
two operations on a full existing relative witness. Each changes just
one endpoint and keeps the other endpoint and base bridge exactly fixed.

Given a section f : (s : G.base) -> G.fibre(s), its higher action
rel f(p) is a seed over any prescribed p : Br G.base s0 s1. The seed
is not assumed to have the requested endpoint values. First use the
source replacement, then the target replacement. The checked
fill_successor_from_replacement constructs FillAt(suc n,G) from
FillAt(n,G) and FixedEndpointReplacement(boundary_n(n,G)).
This gives an explicit route from a replacement algorithm to the
principal criterion; it does not construct the missing hypothesis.
Under a section the replacement hypothesis is strong: together they
imply full successor filling, rather than merely ordinary lifts.

## 2. Section extension without transport along varying states

For a section f at the source, choose a related source input for
every target input b. Use the ordinary right lift there to choose
the common opposite output g(b). At each actual related input,
use the same-depth ordinary right lift at its actual mathematical
state and actual base bridge, giving its own opposite output and
relative witness. Apply the fixed-base target replacement to that
witness with new target g(b). The source output f(a) and its base
bridge are unchanged. The higher lambda over actual related inputs
is the complete section bridge. The left algorithm is dual.

section_right_replace and section_left_replace need only chosen
inhabitants of the input slices, rather than Contr or Total. There
is no inner transport between distinct mathematical states and no
assumed output fibrancy. fixed_transport_from_replacement also
supplies the earlier FixedTransport interface from ordinary lifts
and replacement: it constructs a witness at the actual boundary,
ignoring the supplied transport edge and source witness. This is
an existence construction, not a computation law for transport.

## 3. Actual comparison specialisation

comparison/prescribed_comparison_bridge.ny defines
forward_fixed_replacement and backward_fixed_replacement by applying
XXVIII's actual forward_replace and backward_replace, keeping one
endpoint unchanged and taking the other from the requested input.
The base mathematical states and their bridge are exactly retained.

The two fill1_from_section functions give alternative depth-one
fillers from a depth-zero section. They do not call canonical or
back_canonical as their filler. The four section extension functions
apply the algorithm of Section 2 at arbitrary bridges of section
shapes over the depth-zero comparison families, requiring only
ordinary lift operations and input-slice choices.

The two step_lifts_from_replacement functions apply the actual
forward and reverse projected Step algorithms from XXV, supplying
FixedTransport by the new seed construction instead of by a full
next-depth filler. Their ordinary depth-zero lift is an explicit
argument. No claim is made that the earlier implementation of that
argument avoids all older bridge constructions. These are new
constructions of previously known depth-one existence and projected
extensions, not a new full comparison filler at a higher dimension.

## 4. A stronger internal obstruction

The new obstructions/weak_total_square.ny goes beyond XXV's weak
fibrancy example. WeakTotal A has just the higher choose.p method
returning A.2 a b for every a:A.0 and b:A.1. WeakTotalState includes
a type A, this witness and a centre. The family projecting A from
the state has global sections weak_fill0 and weak_fill1, with
their genuine higher actions. Its depth-zero fixed endpoint
replacement is unconditional: use the given choose method on
the new pair of endpoints.

The label type is the earlier Root codata. root_between builds a
bridge between ANY two Root values by choosing Unit for the present
observation and the constant-Unit Gel relation for the fresh
observation. The two labels r and bad_root have respectively Unit
and Empty as their degenerate root observations. root_distinct
maps any outer equality between them to an inhabitant of Empty
by outer.ap and outer.tr. This uses neither a decision procedure
for equality nor a principle of proof irrelevance.

Use Unit at the vertices, three RRel edges (Gel Unit Unit with
constant Root relation), and one degenerate Unit edge. The square
type RSquare has a field

    Allowed(p,v) = (eq Root p bad_root * eq Root v bad_root) -> Empty

where p and v are the actual perpendicular edge labels x.20
and x.12. This is inhabited if either label is r; it cannot
be inhabited when both are bad_root. The weak total square is
constructed explicitly, with the present choose methods selecting
r on the required side and the fresh choose method connecting
the actual input squares. In the fresh method, the two endpoint
functions already return Empty on any hypothetical input, so
empty_bridge supplies their relative result. connect_square
uses the actual higher action of the record constructor and the
checked 312 permutation. All three clauses of wt_rsquare check.
The state square includes a centre with the chosen good labels.

At the actual base bridge wt_base_bridge of depth-one states,
one of the two perpendicular edge labels is prescribed bad_root.
There is a full seed_square at that exact base bridge, with both
endpoint labels r. Prescribe the target witness bad_label. For
ANY source witness z, a relative witness w over this bridge
would have (sym w).ok : Allowed(bad_root,bad_root). Apply it
to (rfl.,rfl.) to derive Empty. This is no_left_square.

Consequently the following are all internal refutations:
no_depth_one_lifts, no_depth_two_fill, no_fixed_replacement1,
no_seeded_left_extension and no_generic_successor. The seeded
one-sided refutation gives the entire opposite witness freedom
to the proposed extension. It does not conflate the stronger
two-endpoint replacement criterion with the principal one-sided
problem. These functions derive Empty from explicitly specified
hypotheses; no closed inhabitant of Empty is added. The complete
lower-depth fillers are global functions, not disconnected
choices at an individual boundary.

The construction is a generic family obstruction, not a
counterexample to the actual FibIso families. It also does not
rule out a more restrictive extension algorithm on their
actual child states, or a direct structural construction that
uses their recursive comparison methods.

## 5. Exact-source development environment

The first commit adds a one-day source-only archive to the
standard check job using git archive HEAD. This avoids the
reconstructed dependency workflow used in XXIX and XXX.
It includes only tracked files of the actual checked commit;
no pinned compiler, credentials, build output or untracked
files are added. The previous private reproduction-bundle
restriction is unchanged. CI run 47618152707 passed on the
setup commit 4cb13ece48c7059f7c5f83738050e1907dba153adef1dbd89aed65f97bef985e.
The checked-source artifact 15973519221 was downloaded and
extracted; git get-tar-commit-id reported the actual PR
verification commit c7b6fe5b7c5ae2fbbd321e1a121dbbf3053d02d6baabbb878d2f1e8ee3c00604,
matching PR metadata. The compiler separately recovered from
the earlier pinned archive has SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
All three new sources were formatted and then checked together
against this complete source tree with the pinned compiler;
the final combined source-only command exited zero. The three
committed blobs match those locally checked bytes exactly.
The manifest registers 140 cases. The obstruction is a positive
source case, not an expected conversion rejection.

Temporary development probes used holes to inspect the
higher-dimensional boundary types; these are absent from the
committed sources. All existing mathematical source bodies,
names, test expectations and archived reports are unchanged.

Reproduce from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/prescribed_bridge.ny comparison/prescribed_comparison_bridge.ny obstructions/weak_total_square.ny

## Next constructive obligation

Do not infer a successor from complete lower-depth fillers
or from the existence of a seed and a depth-zero patch alone:
the new counterexample rules out those generic arguments.
For the specialised comparison families, investigate the
fresh methods over the fixed base bridge, preserving every
prescribed lower face, and use the liberty to choose the
opposite endpoint. The direct section method removes the
need to separately transport along varying input states
if this specialised replacement can be constructed; it is
not a proof that such replacement is necessary.

Independent positivity, termination, productivity, universe
stratification, consistency and universe fibrancy remain
open. This checkpoint introduces no axiom or proof hole.
The PR remains a draft and is not to be merged without
the owner's instruction.
