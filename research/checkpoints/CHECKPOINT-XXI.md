# Checkpoint XXI — dependent comparison-fibre decomposition

## Status and reproducibility

The exact-head XX reference run 47547500870 passed 85/85 registered
tests (including expected negative controls). Its downloaded report
records commit 1323fe672d1c6d913b5d4033a468956e3793c6abdf5cdbdf4fe38a50b8fcfb27,
no uncommitted source, and the pinned binary SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The five new modules were checked against the XX iteration bundle,
using the same executable (Narya revision 900e3a04). Each final
source-only command exited 0 with no error, bug, hole, or axiom
diagnostics. Their Git blob hashes match the locally checked bytes.
They are registered for independent exact-head CI.

The main result is a uniform dependent decomposition of both full
comparison boundary fibres over their actual first projection. It is
not an unconditional construction of the first or second fillers,
or a dimension-polymorphic comatch.

## 1. Lift a dependent sum along the actual boundary

dependent_boundary.ny introduces DepSplit(G,H): a base map g, a
dependent code C(s,v) over v:H.fibre(g(s)), and an outer equivalence

    E_s : G.fibre(s) ~ Pair(H.fibre(g(s)), C(s,-)).

Its induced FamMap uses the first component of E_s.to. Given a
prescribed boundary r in G, dep_boundary computes both endpoint
pairs by E_0.to(z0), E_1.to(z1), and the next code is

    rel C(r.s2) v (E_0.to(z0).snd) (E_1.to(z1).snd).

The equivalence of the full new fibre is the composition of
point_eqv (using the actual source endpoints and their images)
and pair_bridge_eqv. In particular it does not replace the given
endpoint witnesses by canonical choices or apply next with inverse
images and then silently identify those images with the endpoints.

dep_boundary_first holds by reflexivity as an equality of entire
FamMap records: the induced map of the lifted decomposition is
map_boundary of the old induced map. Iteration on Dim gives
dep_split_n and dep_split_first_n. The latter is an outer equality
at variable depth, proved by induction using outer.ap, not by
function extensionality.

OverSplit(G,H,m) explicitly indexes the decomposition by the actual
map m and includes a first-projection law. dep_over reindexes along
the full map equality by outer path induction, and dep_over_n
instantiates this at arbitrary depth. over_pack_first derives the
corresponding first-projection law for the inverse equivalence.
Thus both unpacking and packing preserve the actual projected
fibre at least up to outer equality. No judgmental equality of
the inverse packing algorithm at variable depth is claimed.

## 2. Specialised comparison decomposition

comparison_decomposition.ny instantiates the construction with
ForwardFamily, BackwardFamily, and FibrancyFamily. At depth zero
both full comparison fibres are literally dependent pairs:
the first component is isFibrant(B) or isFibrant(A), and the code
is FibIso at that witness and the other supplied fibrancy witness.
The zero-depth equivalences are identities.

ForwardSplit(n) and BackwardSplit(n) are OverSplit over the actual
map_n actions of forward_first and the already existing
backward_first from XX. Hence for either direction, writing
F_n(s) for the full boundary fibre and O_n(s) for its projected
fibrancy fibre, we have the internal outer equivalence

    F_n(s) ~ Pair(O_n(s), C_n(s,-)).

The code families are ForwardCodeAt and BackwardCodeAt. Both
unpack_first and pack_first laws are checked. This is a full
fibre equivalence, not a projection-only reconstruction.
The retained code starts at FibIso and is recursively the
relative dependent comparison bridge, with outer reindexing
as needed.

## 3. Exact fibre of the first map and split sections

dependent_sections.ny proves fst_fibre_eqv: a dependent code
P(v) is equivalent to the outer fibre of the projection
Pair(X,P)->X at v. The two directions are pairing with reflexivity
and transport in P; the inverse law uses outer path induction
with explicitly generalised endpoints.

over_code_fibre transports this equivalence through an OverSplit
using sigma_eqv and the first-projection law. For every state s
and supplied first value v, the result is an Eqv between the
retained code and the outer homotopy fibre of the actual first
projection at v. This gives an exact dependent lifting target
rather than an arbitrary type of auxiliary observations.

FirstSection chooses first observations on every base state.
CodeSection is a dependent second section at that choice.
PathSection additionally receives v and a path f(s)=v.
path_section extends an already supplied CodeSection by outer
path elimination; restrict_path_section specialises to reflexivity.
This extension, if expanded, is transport of a supplied value.
It is NOT a guarded implementation of the future recursive
comparison function.

section_join and section_unjoin convert a split section into a
full filler and vice versa. The latter uses the actual map to
choose the first component and the checked first-projection law
to reindex the code. section_join_round proves an outer round
trip for each entire full witness, by pair_rebase and the
equivalence law, not merely for its first projection. No
function extensionality or equality of the whole section types
is assumed.

## 4. Actual reverse requests and the exact remaining goal

comparison_requests.ny defines ForwardCompareFill(n,f),
BackCompareFill(n,f) and BackPathCompare(n,f). In particular,

    BackPathCompare(n,f) =
      (s : base(boundary_n n BackwardFamily))
      (v : BackFirstAt n s) ->
      eq (BackFirstAt n s) (f s) v ->
      BackwardCodeAt n s v.

back_request_code accepts XX's BackFirstRequest(n,f), extracting
its actual state, changed first value and path. back_fresh_code
instantiates this with the existing back_fresh_request and
returns the exact code at back_required_child and
back_required_first. It calls a supplied path-aware comparison
section, so no existence or productivity of that section is
established. A recursive implementation should carry the path
as state, rather than wrap an unguarded recursive comparison
in outer transport. The conditional adapter back_compare_path_section
alone is not such an implementation.

ForwardSplitFill packages a first and dependent comparison
section. BackPathFill packages a first and path-aware comparison
section. Their join/unjoin maps give mutual derivability with
FillAt at every internal n, with a pointwise full-witness
round trip in both directions (the direction meant here is
forward-family and backward-family, not both inverse laws).
SplitComparisonFillers quantifies over all internal dimensions;
split_bisim and split_from_bisim establish mutual derivability
with the original FibBisimulation using XVII. This is not an
unconditional inhabitant or an equivalence of witness types.

## 5. Conversion regressions

comparison_decomposition_probes.ny supplies six rfl. checks:
the forward and reverse codes at one and two boundary steps
convert to the original dependent FibIso bridge and square code
types, with the exact given second witnesses. The two square
unpack checks identify the forward maps of the decompositions
with the literal pair of projections of the complete witness.
No historical canonical first filler is assumed, and no
judgmental conversion law for the inverse packing or arbitrary
variable n follows from these concrete probes.

## 6. Remaining construction and scope

The geometric and dependent interfaces needed for the split
successor are now in place. A full solution must still provide
the first sections and dependent comparison sections, especially
their fresh higher-codata methods, at arbitrary internal n.
For reverse comparison the path-aware interface is explicit;
the first section needed to build its fresh requests must itself
be constructed. The earlier present-axis and fresh local
observation packages do not imply a variable-dimensional
comatch or joint realisation with the chosen first section.

A promising next investigation is whether a closed codata
presentation with fixed method signature can interpret the
uniform boundary observations into actual first and second
fillers, avoiding an internal comatch with a variable number of
present axes. Test that on the actual types, not just a packed
observation record or a Root reconstruction. The Root obstruction
does not rule out an assembler with additional fresh data, and
does not prove the need for a language extension.

The independent productivity, positivity, consistency,
stratification and universe fibrancy obligations remain open.
No new axioms or holes are used.

## Commands

From fibrancy/tests run the pinned executable with

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v FILE

on dependent_boundary.ny, comparison_decomposition.ny,
dependent_sections.ny, comparison_requests.ny and
comparison_decomposition_probes.ny. All final checks exited 0.
During iteration the field name split caused a parse error,
resolved by using equiv; the direct match on the projection of
a fibre path did not generalise the dependent endpoints, fixed
with an explicit endpoint lemma fst_fibre_round. The final
checked sources contain neither error. Earlier historical
sources and archived reports are unchanged.
