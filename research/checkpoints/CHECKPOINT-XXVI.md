# Checkpoint XXVI — identity-comparison cancellation and rebasing

## Scope and evidence

Continue the same research/one-sided-lifts branch at XXV head 6ce1c53.
Standard CI run 47559683992 passed all 115 registered cases. The
downloaded report records the clean verification tree
0e37a405c4eb3cf4b195a1a2a58648c1709c8dc1c8578f12a33c6210c13999f4
and the pinned compiler digest
aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d.
Four new positive modules were formatted with Narya 900e3a04 and
checked together source-only with exit zero. The fifth module is
an expected E0401 judgmental conversion rejection at
bad_comparison_unit. All five committed blob hashes match the locally
checked bytes. The manifest now registers 120 cases.

XXVI investigates the special coherence already carried by FibIso,
rather than the generic implication from ordinary lifts refuted in XXV.
The new constructions rebase actual comparison witnesses along
identity comparisons, retaining the original equivalence. They do not
establish that such rebasing solves the full fixed-opposite transport
problem on the actual Total input slices.

## 1. Identity comparisons and cancellation

comparison/identity_comparison.ny proves by reflexivity that next of
the actual identity equivalence is the actual identity equivalence on
the relative type, including its inverse data. This is next_id_law
at arbitrary nondegenerate bridges of types.

fib_id_compare constructs FibIso A A (id_eqv A) f f. Its four local
fields are reflexivity proofs; its recursive field calls the same
construction on the actual relative type and child fibrancy witness.
The next_id_law conversion makes the recursive comparison type match
exactly.

For a fixed equivalence e:A~B and a fixed source fibrancy f, given
w:FibIso A B e f g and v:FibIso A B e f h, fib_common_source produces

    FibIso B B (id_eqv B) g h.

The four local fields are built at a genuinely arbitrary bridge of
A, B, e, f, g, h and the two comparison witnesses. Each local
transport/lift pair is an observation of the same LocalSpec.
local_pair_path composes the paths to and from its selected
observation; these paths exist by the checked local contractibility
construction. pair_encode converts the resulting equality of complete
dependent pairs into the actual two comparison proof fields.
The recursive field cancels the common source at the child selected
by the original next equivalence. The result is the full identity
comparison, not just the four local equalities.

The dual fib_common_target cancels the common target of
FibIso A B e f g and FibIso A B e h g, producing
FibIso A A (id_eqv A) f h. For its recursive field at a0,a1,
choose b0=e0.to(a0), b1=e1.to(a1). The actual inverse laws
e0.fro_to(a0), e1.fro_to(a1) align the source child with the
prescribed a0,a1. The existing next_at and id_compare_at perform
that alignment on the complete child comparison before the recursive
call. No outer equality of fibrancy codata or function extensionality
is required.

## 2. Composition that leaves the underlying equivalence unchanged

comparison/comparison_rebase.ny defines pair_code_cat by decoding
two dependent-pair equality codes to outer paths, composing the paths,
and encoding the complete result. This handles the dependency of the
lift proof on the transport proof.

fib_postcompose takes

    w : FibIso A B e f g
    v : FibIso B B (id_eqv B) g h

and returns FibIso A B e f h. At an arbitrary actual bridge it
composes the complete pair code of w at a with that of v at e.to(a).
The recursive field uses w.id and v.id at the same B input endpoints.
The identity child conversion applies; the original child equivalence
is exactly next(e), not an independently chosen equivalent map.

fib_precompose takes an identity comparison on A, followed by
the actual comparison over e. It maps the entire source
transport/lift pair by the actual relative equivalence, applies
outer.ap to its outer path, then composes with the original pair
code. The recursive call uses the inverse-image endpoints of the
actual B inputs. Both constructions use direct recursive calls
in their id methods.

Together with cancellation, these supply reflexivity, symmetry and
transitivity witnesses for the identity-comparison relation. No
higher groupoid coherence or equality of entire comparison proofs
is claimed. This is composition by identity comparison only, not
composition over two arbitrary nonidentity equivalences.

In particular forward_identity/forward_from_identity give the two
maps between FibIso A B e f g and

    FibIso B B (id_eqv B) (transfer A B e f) g.

The backward maps use the analogous source comparison with
back_transfer. The first fibrancy witness is unchanged. These are
actual ways of constructing codes at the specified fibrancy witnesses,
not an assertion that the maps are inverse as higher-codata values.
One can also use cancellation over a common calibration different
from the equivalence of the comparison one wants to rebase, and
then pre- or postcompose. This is the special operation made
available by the comparison structure, rather than ordinary LiftOps.

## 3. Arbitrary-depth action on the full comparison witness

comparison/rebase_tower.ny defines ForwardActionFamily: the base
contains the actual ForwardState and the old/new B fibrancy
witnesses. Its fibre is the pair of complete codes for the
original comparison to the old witness and the identity comparison
from the old to the new witness.

forward_action maps this to the actual ForwardFamily, retaining the
state, with fibre value (new, fib_postcompose(...)).
BackwardActionFamily and backward_action are dual, using a
new-to-old identity comparison on A and precomposition.
Applying map_n yields full forward and reverse comparison witnesses
at the respective composed boundaries at arbitrary internal depth.

The generic map_compose_n theorem proves preservation of composition
of the entire FamMap (base and fibre map) by induction on Dim.
Applying it to the action and the actual first-projection map
proves forward_action_first_n and backward_action_first_n. These
equalities certify that the projected first is the higher action of
the specified new fibrancy witness, rather than one chosen by a
new comparison filler. At variable depth the equality of maps is
outer equality, not claimed judgmental. The bridge-depth probes
convert by reflexivity.

No next-depth comparison filler or full comparison fibrancy is
used to define these operations. The supplied paired comparison
data include all their actual prescribed faces. The output
boundary is the image of those faces under the action. It is not
an arbitrary independently specified output boundary. This
distinction is essential when one endpoint of a relative witness
must remain fixed.

## 4. Unit laws and the precise remaining boundary problem

tests/rebase_probes.ny proves left and right unit laws for
pair_code_cat by path induction with generalised endpoints.
The post_right_unit and post_left_unit laws instantiate the complete
local right-unit law at arbitrary nondegenerate actual comparison
bridges. They preserve both outer equality proofs, not only the
first observation. The two actual action first-projection
regressions hold by reflexivity at bridge depth.

The same positive module constructs copy_compare between a fibrancy
witness and its full five-method forwarding copy. It uses local
reflexivity and the identity comparison of the actual child
fibrancy witness. The actual forward_copy_rebase then constructs
the original comparison over e with the copied first witness.
This is a positive identity-comparison rebase despite the already
checked rejection of a judgmental outer eta law for such copies.

The negative control tests the stronger whole-code judgmental unit:

    fib_postcompose A B e f g g w (fib_id_compare B g) = w

by rfl. The pinned compiler rejects it at the intended probe with
E0401 (unequal head terms, does not equal). This does not refute a
propositional outer unit theorem or an explicitly constructed
relative rebase preserving arbitrary endpoint codes. It does show
that a bridge obtained by applying the composition map cannot
silently be assigned an unchanged independently prescribed code
at an endpoint.

An uncommitted probe for a general outer UIP proof by a simultaneous
match of two equality proofs was also rejected. This is not a
theorem refuting outer UIP. Neither UIP nor an extensionality axiom
was added or used in the final constructions.

## 5. Next mathematical target

Use the common-source cancellation on the target comparison
choices over an actual Total input slice: these choices have a
fixed target comparison state. The identity action can change the
first comparison witness without outer equality of that entire
codata value. To use it in the section lift, however, one must
construct the compatible relative identity-comparison data and
ensure that the independently prescribed comparison codes at
the endpoints are retained, rather than replacing them by the
codes obtained by composition.

The local unit laws supply part of this alignment. They do not
give an outer equality of full codata, so the full code alignment
and recursive method are still open. Do not use the composed
boundary as if it were the original fixed-opposite boundary.
In particular the construction is not a solution of the narrower
XXV transport problem, an all-dimensional comparison lift, or
unconditional higher bisimulation. Independent productivity,
termination, consistency, universe stratification and universe
fibrancy remain unestablished.

## Reproduce

From fibrancy/ with the pinned compiler:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison/identity_comparison.ny comparison/comparison_rebase.ny comparison/rebase_tower.ny tests/rebase_probes.ny

The final combined command exited zero. For the negative control run
the same flags on tests/negative_comparison_unit.ny, which exited
one with the expected error at bad_comparison_unit. All four
positive modules and the negative control are registered in the
standard suite. No new axiom, proof hole or unguarded self-recursive
proof of an arbitrary proposition is introduced. The existing
mathematical source bodies and historical reports are unchanged.
