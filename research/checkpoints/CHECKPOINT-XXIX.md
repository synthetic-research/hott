# Checkpoint XXIX — compatible patch packing and exact endpoint requests

## Result and scope

XXVIII supplies a replacement operation at one distinguished axis and
its higher action on compatible patch-domain data. That did not construct
a patch-domain preimage for a supplied higher witness and independently
chosen replacement endpoint values. Here that input is constructed.
The final interface consumes an ordinary complete relative witness of
boundary_n(n,G), and any two new values at its original endpoint states,
and produces a bridge between exactly those endpoint values.

The output base bridge is chosen, not prescribed. This is essential.
It is not FixedTransport or the desired one-sided lift over the original
base bridge. In particular, variation of the actual mathematical state
along a Total input slice has not been factored or solved.

## 1. Generic packing with independent replacement values

In boundary/endpoint_pack.ny, let m:G -> H be a FamMap. Its replacement
family has base Pair(G.base)(s -> H.fibre(m.base(s))) and fibre G.fibre(s).
The original witness is retained; the independent replacement value
is a parameter of the base. There are old and new projection maps
into G and H respectively.

At the next boundary, the two prescribed endpoint parameters are
m.fibre of the original prescribed endpoint witnesses, and the
interior parameter is the independently supplied replacement value
at the projected boundary. replacement_boundary packs all this into
the boundary of the replacement family. Its two projection laws are
judgmental. replacement_pack_n iterates the construction on internal
Dim; replacement_pack_old_n and replacement_pack_new_n give outer
equalities of the full base and fibre maps, by outer.ap and structural
induction, not outer function extensionality.

Given an actual replacement map p:ReplacementFamily(G,H,m) -> K,
replacement_apply_n applies its higher action to the packed input.
replacement_apply_projection_n carries a projection equation of p
to every depth. In particular if K=G and m after p is the new projection,
replacement_apply_new_n recovers the independently supplied complete
replacement value at the old projected boundary. If another projection
q after p agrees with q after the old projection, then
replacement_apply_preserves_n preserves that complete projection
throughout the packed boundary. Neither requires higher fillers.

For the endpoint application take G here to be boundary_family(F)
and H=ProductFamily(F,F), with m projecting the complete endpoint
states and values of the distinguished axis. endpoint_pack_bridge
checks the explicit bridge-depth base law by reflexivity: both
lower parameter faces use the old endpoint values and the new
endpoint bridges are supplied as the interior parameter.

## 2. Ordinary outermost axis and product of endpoint cells

In boundary/endpoint_axes.ny, endpoint_axis_in and endpoint_axis_out
are full FamMaps moving the outermost prescribed axis to the innermost
position and back. Adjacent exchanges use the existing swap_boundary_base
and sym on the entire fibre. Both composition laws hold as outer
equalities of whole FamMaps at internal n. This is stronger than
just rearranging a dimension label or forgetting a face.

endpoint_product_n and endpoint_product_out_n pack and unpack the
two separate complete endpoint cells as one product cell, also
with two roundtrip equalities of complete maps. The bridge-depth
exchange/projection law is by reflexivity. Induction proves
endpoint_axis_values: the endpoint projection after rotating in
is the packed pair of original outermost endpoint cells.
endpoint_axis_out_values proves the corresponding extraction law
after rotating back, using both roundtrips and the projection law.
These maps do not use comparison-specific fillers.

## 3. Exact endpoint request

In boundary/endpoint_request.ny, FullWitness(G) is the dependent
pair of a state and its fibre witness. For U=boundary_n(n,F),
the input is an actual boundary r of U, its full relative witness
w, and arbitrary new values v0:U.fibre(r.s0), v1:U.fibre(r.s1).

endpoint_request_pack rotates the original full witness, packs
(v0,v1), and reindexes the latter along the outer equality of
the projected base maps. endpoint_request_new_law certifies
recovery of that packed pair as a complete state/value pair.
endpoint_request_apply applies a supplied zero-depth endpoint
replacement map, extended by replacement_apply_n, then rotates
the full output back to the original axis order.
endpoint_request_values proves that its two endpoint cells agree
by outer equality with precisely the specified two original states
and replacement values. This uses the full map equalities above,
including both the base and dependent fibre data.

EndpointBridge(U,v) is the type of a pair consisting of a base
bridge between v's two states and a relative fibre witness between
v's specified values over that bridge. endpoint_request_exact
reindexes the complete result along the endpoint recovery equality.
It returns an inhabitant of exactly

    Pair (Br U.base r.s0 r.s1)
         (p -> rel U.fibre p v0 v1).

This is a constructive endpoint replacement theorem conditional on
the supplied zero-depth replacement map and its endpoint law.
The returned p is not asserted equal to r.s2. No identification of
unrelated codata or outer function extensionality is used.

## 4. Actual comparison specialization and the remaining face issue

comparison/endpoint_pack_comparison.ny adapts the generic pair
records to the nominal forward and backward XXVIII patch states,
then uses forward_endpoint_new and backward_endpoint_new, not a
new canonical-filler hypothesis. The independent endpoint
projection laws are by conversion. The packed Step laws use
replacement_apply_preserves_n with the same longitudinal maps as
XXVIII. These are equalities of the whole StepPackage map before
the final endpoint reindexing, not claims of equality of full
comparison codes or of the reindexed output's other faces.

The two bridge-depth side laws give the actual output base:
the new distinguished endpoint bridges are v.fst and v.snd;
the other two old sides are acted on by the replacement map at
unchanged endpoint values. We do NOT equate these side outputs to
the old supplied relative witnesses. This is the precise remaining
coherence requirement. The generic theorem is independent of any
judgmental whole-codata unit law, and the previous negative
judgmental unit controls remain relevant. No new negative control
or impossibility theorem for the unchanged-endpoint patch is claimed.

forward_request_replace and backward_request_replace specialize
endpoint_request_exact to the two actual comparison families.
Given a full bridge at depth n, they return a complete bridge
between the new specified witnesses at the same two depth-n
states, with an existentially chosen base bridge. A one-sided lift
can supply the input bridge, but using this result alone to force
the opposite endpoint would change the supplied base bridge and
would therefore not solve the original filling problem.

## 5. Verification and provenance

XXVIII standard CI run 47565759826 passed all 128 registered
cases. Its downloaded report records clean verification tree
344b806565b0ae360ee3a32cc66f94c36e448914cf3ee52230a8fcd6c7a2ea7c,
and pinned Narya 900e3a04 executable SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.

For this iteration the available local source bundle is the
archived XXII flat source layout (artifact 15945449022), not a
complete checkout of XXVIII. The three generic modules were
checked and formatted with the exact pinned executable against
that earlier mathematical infrastructure. Their final combined
source check exited zero. The comparison integration was also
checked against a temporary local implementation of the XXVIII
interface using the older Step decoders, with the same nominal
types, base maps and longitudinal conversion laws. That local
stand-in was NOT committed and its acceptance does NOT verify
the actual XXVIII implementation. The new source uses the real
endpoint_patch_tower import. The four committed source hashes
match the formatted local files after adapting import paths to
the current subject-based layout. Standard CI on the exact
new head is necessary for independent verification of the actual
integration and formatting. The manifest now registers 132
cases. No earlier mathematical source or historical report is
changed, and no new axiom or proof hole is introduced.

## Next mathematical target

The patch-domain existence issue and the conversion to the actual
outermost one-sided request are addressed. The missing stronger
operation must retain the base bridge, including all comparison
side faces. Investigate whether the unchanged-endpoint patches can
be aligned to those original faces by suitable relative
observation witnesses, without claiming outer codata eta.
Even such a boundary alignment needs to account for variations
of the actual mathematical state along the Total input slices.
Neither the fixed-opposite transport nor ComparisonDiagonalLifts
nor independent positivity, productivity, consistency or universe
fibrancy is established by this checkpoint.

Reproduction against the current branch from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v boundary/endpoint_pack.ny boundary/endpoint_axes.ny boundary/endpoint_request.ny comparison/endpoint_pack_comparison.ny

The PR remains open and unmerged.
