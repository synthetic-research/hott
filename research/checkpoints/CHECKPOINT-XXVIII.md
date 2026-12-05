# Checkpoint XXVIII — relative identity-code construction and longitudinally preserving endpoint replacement

## Result and scope

XXVII's relative composition restored independently prescribed comparison
codes once a relative identity comparison was supplied. Here that input is
constructed rather than assumed, in the case where the mathematical base
states and their bridge are unchanged, an existing complete comparison
bridge is supplied, and the new relative first fibrancy bridge may be chosen.
The new construction preserves every present method of the original first
bridge, constructs the relative identity code with the exact specified
endpoint codes, and restores the full new endpoint comparison witnesses.
Both forward and backward constructions check.

This is a constructive result on actual relative codata, not another
equivalence of open criteria. It does not prove the uniform comparison
lifts. Earlier decode_step and decode_back already reassign endpoints and
preserve the projected Step; the additional result here is explicit
relative identity data for the chosen new first bridge, with the prescribed
cancellation codes and a reconstruction from the supplied witness.

## 1. Local dependent-pair patch with its relative code

In fibrancy/comparison/fibrancy_bridge_patch.ny, patch_pair takes
two endpoint dependent pairs u0,u1, replacement pairs v0,v1, their
complete PairCode values q0,q1, and an actual relative pair w between
u0 and u1. It decodes the codes to outer paths and transports the entire
relative pair via tr2. patch_pair_code_at constructs the relative
PairCode between w and the patched pair, with exactly q0,q1 on its
endpoints, by eliminating the four outer equality proofs after
generalising their endpoints. patch_pair_code supplies the dependent
pair adapter. The reverse versions transport in the opposite direction
and preserve the given reverse codes; they do not silently replace
those codes by an inverse followed by another inverse.

## 2. Construct the relative identity comparison

For an arbitrary type bridge A2 between A0,A1, old endpoint fibrancy
witnesses f0,f1, new witnesses g0,g1, identity comparisons ki from fi
to gi, and w : Br isFibrant A2 f0 f1, patch_fibrancy constructs

    w' : Br isFibrant A2 g0 g1.

It copies w's five present methods, including its actual child
fibrancy witnesses, without any transport or forwarding copy of
the whole child. The four fresh local methods are obtained by
patch_pair on the complete transport/lift pair; the fresh identity
method recurses directly on the supplied actual child and the endpoint
identity codes at that child. The required axis permutation is explicit.

patch_fibrancy_code constructs

    Br FibIso A2 A2 (rel id_eqv A2) w w' k0 k1.

The present local proof methods are reflexivity because the present
observations were copied. The present identity method is the identity
comparison of the unchanged actual child. The fresh local proof methods
are the components of patch_pair_code, and the fresh identity
method calls patch_fibrancy_code at the child. The new first bridge
and its relative identity code therefore exist without a separately
assumed relative comparison. The reverse-oriented functions
patch_fibrancy_back and patch_fibrancy_back_code do the same for
ki : FibIso Ai Ai (id_eqv Ai) gi fi and return the code from w' to w.
Neither construction claims a code between w and an arbitrary
independently prescribed replacement bridge.

## 3. Actual forward and reverse comparison endpoints

In endpoint_patch.ny, start with an actual RelativeState r and
w : RelativeFibre r, and choose any new complete endpoint witnesses
v0,v1 in the same mathematical states. XXVI's common-source
cancellation applied to the old and new endpoint comparison codes
constructs the specified endpoint identity codes.
forward_replace_first and forward_replace_identity apply the
patch above to w.fst. forward_replace_composed uses XXVII's
post_cancel_relative with the constructed relative identity code,
thereby restoring the independently prescribed endpoint comparison
codes. No next-depth comparison filler or full comparison-fibre
fibrancy is used as an input to this construction.

forward_replace_code copies the five present comparison methods
from w.snd (which are well typed since the first bridge's present
methods are unchanged), using the composed comparison's fresh methods
at the new endpoint codes. forward_replace returns the full pair.
The reverse construction uses common-target cancellation and the
reverse-oriented patch followed by pre_cancel_relative, then copies
the same five present methods of the original comparison code.

The complete projected Step is preserved by reflexivity in both
directions: forward_replace_step and backward_replace_step.
The initial direct attempt to identify the two nominal Step types
failed conversion even though their field types agree. The final
laws use explicit forward_step_retarget and backward_step_retarget
record adapters, including the reverse dependent child record.
No outer equality of whole codata, function extensionality, or
judgmental eta is asserted.

## 4. Full longitudinal map at arbitrary additional depth

endpoint_patch_tower.ny makes the old and new complete endpoints
over the same mathematical states explicit in the patch base, with
the original complete relative witness as its fibre. There are old
and new FamMaps into the actual boundary_family of each comparison
family. The common longitudinal target is the previously established
StepPackage, using the inverse of the actual Step representation.

The two maps into this common package are judgmentally the same
as shown by forward_endpoint_step_law and backward_endpoint_step_law
with rfl. This preserves the complete base and fibre maps, not only
the first fibrancy witness or individual local observations. Using
the previously proved composition law for map_n, the two
endpoint_step_n theorems establish the outer map equalities through
arbitrary additional internal boundary axes. These are uniform
functions on the actual patch-domain boundaries with all their
supplied data; not a proof that any independently specified new
higher comparison boundary lies in the image of the patch map.

## 5. Verification and research boundary

XXVII CI run 47564157687 succeeded with 125 registered cases.
All three new modules were formatted and checked together with
pinned Narya 900e3a04, SHA-256
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
The final combined source-only check exited zero. All three
committed blob hashes match the formatted bytes checked locally.
The manifest now registers 128 cases for independent standard CI.
No existing source proof bodies, historical evidence or negative
controls are altered.

The remaining fixed-opposite transport problem is not just changing
endpoint comparison witnesses over fixed mathematical states:
along the actual hereditarily inhabited input slices, the source
child state, its equivalence and relative mathematical bridge can
also vary. The construction here chooses the new relative first
bridge and requires compatible patch-domain data at additional
axes. It does not establish a uniform patch preimage for arbitrary
such states and faces. Do not use the higher action as if it were
an arbitrary-dimensional filler. The next constructive task is to
factor the actual slice variation into a mathematical-state change
and a compatible endpoint patch, or identify an obstruction to that
factorisation. Full diagonal lifts, higher bisimulation, universe
fibrancy and independent termination/productivity, positivity and
consistency remain open.

Reproduction from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison/fibrancy_bridge_patch.ny comparison/endpoint_patch.ny comparison/endpoint_patch_tower.ny

The PR remains a draft; no merge.
