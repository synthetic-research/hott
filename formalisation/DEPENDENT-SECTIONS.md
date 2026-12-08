# Dependent sections, hereditary slices and type-former closure

Audit snapshot [38188f7](https://github.com/synthetic-research/hott/tree/38188f778f033562f5d8a3a02429a364f2101fbf2f484a94af37f962933886ba). Read all six target modules forward_specs, backward_specs, compatible_sections, weak_compatible_sections, fibrant_pi and fibrant_sigma; supporting sources fibrant_slices, hereditary_assembly, observations, section_lifts, and selected definitions in local_boundary and hereditary_inhabitance. Upstream comparison: [fibrant_types.ny, lines 68–161](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/fibrant_types.ny#L68-L161). This is source inspection, not a new execution, exhaustive novelty search or conversion comparison of the resulting witnesses. All target modules are manifest entries expected to accept with parametric flags.

## 1. Closure under Σ and Π

Both local fibrant_sigma/fibrant_pi and upstream 𝕗Σ/𝕗Π have the same mathematical premises A:Type, P:A→Type, Af:isFibrant A and Pf:(a:A)→isFibrant(P a). The dependent function Pf supplies higher action, not merely an external list of pointwise choices. Local Pair and upstream Σ have the same record signature; local Pi and upstream Π are dependent functions. No explicit funext argument or axiom occurs in either of these upstream clauses or local target modules. Upstream's later W/M developments do use further axioms; do not attribute those to the Π/Σ proof.

### Sigma

Given a bridge of states, write R=A2, P2 for the relative fibre family and Af2,Pf2 for higher fibrancy data. For u=(a,x) at the source, take b=Af2.trr(a), p=Af2.liftr(a):R(a,b). The target is (b,Pf2(p).trr(x)) and the lift is (p,Pf2(p).liftr(x)). The reverse uses trl/liftl. This matches upstream componentwise clauses.

For given u0=(a0,x0),u1=(a1,x1) the bridge is represented by Σ(p:R(a0,a1)).P2(p,x0,x1), with fibrancy witnesses Af2.id(a0,a1) and p↦Pf2(p).id(x0,x1). Upstream id_Σ_iso and local sigma_child_eqv give the corresponding coherent record equivalence by reflexivity. The local sigma_presentation groups right, left, and child state/equivalence for the shared ClosedLiftPresentation interpreter. Upstream recursively applies 𝕗Σ and transfers using 𝕗eqv. These are alternative proof architectures; equality of the resulting fibrancy structures is not established.

### Pi and the complete input slice

For a given source function f0 and target argument b:A1, set a*=Af2.trl(b), r*=Af2.liftl(b). Both upstream and local choose g(b)=Pf2(r*).trr(f0(a*)). A bridge of functions requires a witness P2(r,f0(a),g(b)) for EVERY (a,b,r:R(a,b)), not only the chosen r*. The issue is aligning these values while holding the target output fixed.

Local fibrant_slices defines S_b=Σ(a:A0).R(a,b) with centre (a*,r*). Given coherent fibrancy of R (a bridge of endpoint fibrancy witnesses), the child of S_b along a state bridge and arbitrary endpoints is itself represented by a source slice of the transposed relative relation, with the specified higher fibrancy. slice_child_eqv uses sym in both directions, with reflexivity laws. This gives slice_hereditary via ClosedPresentation; target_slice_hereditary is dual. No outer contractibility is asserted.

For arbitrary u=(a,r):S_b choose the inner bridge p:u→(a*,r*) from hereditary inhabitance. Define H(z)=isFibrant(P2(z.snd,f0(z.fst),g(b))). H is supplied by Pf2(z.snd).id. The canonical lift at (a*,r*) is transported backwards along the higher action rel H p into the required fibre at u. This is pi_right; pi_left is dual. Upstream 𝕗Π performs the corresponding alignment via higher squares and transport, without naming S_b as a hereditary slice. We have not established equality of the exact selected square/lift terms.

For arbitrary endpoint functions f0,f1, the child is a dependent product over I=Σ(a0:A0).Σ(a1:A1).R(a0,a1), with output P2(r,f0(a0),f1(a1)). Locally Inputs groups the first two components as a pair. fibrant_inputs obtains fibrancy of I via fibrant_pair and fibrant_sigma, and the child family is fibrant by Pf2.id. pi_bridge_eqv (hereditary_assembly) represents the full bridge by this product, with explicit inverse and reflexivity laws. Upstream id_Π_iso instead curries over a0,a1,r and recurses using three nested 𝕗Π applications. Local pi_presentation feeds this child to the same interpreter used for Σ.

## 2. Three different section theorems

### CompatibleSection: outer contractible local tuples

SectionSpec data: A,B,e:Eqv A B,O:B→Type, Code:(a:A)→O(e.to a)→Type, c:(a:A)→Contr(Σ(z:O(e.to a)).Code(a,z)), and a specified selected compatible section. A section is (obs:Π(b:B).O(b), wit:Π(a:A).Code(a,obs(e.to a))).

tuple_path compares the entire observation+code tuple with the selected tuple via c. path_at_image projects it; path_at extends to arbitrary b by transport along the equivalence counit. path_image_law uses image_coherence and the triangle law, ensuring this extension agrees propositionally at image points. For a bridge of specifications with arbitrary given endpoint sections, local_cross transports the selected observation bridge back to the given endpoint observations; full_cross transports the entire tuple. local_coherence equates their first components (using bridge_back_natural, bridge_back_repath and path_image_law), then local_cross_lift transports the second component along that equality. Both observations and code witnesses are retained. bridge_spec packages the result at the next relative level; compatible_section_bridge_eqv represents the whole bridge of sections, and hereditary_compatible_section_over recurses with the representation equivalence. This constructs hereditary inhabitance of CompatibleSection, NOT outer contractibility of the space of sections.

### WeakCompatibleSection: hereditary local tuples

WeakSectionSpec has the same indexing/Code data, but replaces c by Hereditary of the total tuple and omits the supplied selected section. choose_obs takes the centre at e.fro(b) and transports it along the counit. choose_coherence uses the half-adjoint triangle to compare it to the centre at a; choose_wit transports the centre's code witness back. Thus choose_compatible_section supplies the centre without requiring outer contraction.

For a bridge of specifications with arbitrary endpoint sections, weak_bridge_spec indexes over Inputs of the source and target, relates these via input_eqv, and defines relative O and Code preserving both endpoint observations and witnesses. Its hereditary tuple premise is supplied by the higher action of c and pair_bridge_eqv, using hereditary_transfer. pack_weak/unpack_weak and weak_bridge_eqv represent the entire bridge. hereditary_weak_compatible_section_over corecurses, carrying equivalence to the actual relative type. This proves hereditary inhabitance under the stated coherent premise, not from mere pointwise inhabitance.

### SectionFamily: directional lifting

Different construction in section_lifts: SectionShape G=(I,state:I→G.base), SectionValue=Π(i:I).G.fibre(state(i)). Given LiftOps for G and a bridge between shapes with input relation R, section_right requires an OUTER contraction of each SourceInput(b)=Σ(a:I0).R(a,b). Choose a related source at its centre, take the local lift and transport its witness to every other related input along the inverse contraction path, keeping the chosen target value fixed. section_left uses outer contractions of TargetInput(a). Arbitrary pointwise lifts alone do not establish the extra slice hypothesis. The Π-fibrancy argument above uses inner hereditary slices plus extra output-fibre fibrancy, not a direct application of this outer-contractible section theorem. section_boundary_rep and section_rep_n distribute boundaries over sections by a whole-fibre equivalence, preserving the endpoint sections.

## 3. Specialized forward and backward comparison specifications

Forward right spec: for input a:A0 the observation is z=(b:B1,r:B2(e0.to(a),b)); its code consists of outer equality from the image of Af2.trr(a) to b and dependent outer equality of the corresponding lift. ObsFibre in observations is the singleton-like total type, contracted by matching both paths. left is dual. Selected section is the transferred witness and forward_comparison. forward_right_section/forward_left_section extract these fields from arbitrary given higher comparisons.

Backward right spec: index both sides by original A0 (identity base equivalence), observation z=(a':A1,r:A2(a,a')); code compares its image under e1.to,e2.to to the specified target lift. Its total tuple is contractible because the base and fibre maps are equivalences. point_eqv proves equivalence at the image endpoints with precisely e2.to as forward map, via the contraction argument of bridge_equiv but at reflexivity endpoint paths. sigma_contr and over_fibre combine the base fibre and dependent relative fibre; backward_obs_fibre_contr reorders the resulting dependent sum. backward_left_spec is dual. id_compare_at reindexes the child comparison along supplied outer endpoint paths. This is different from choosing an inverse input for each observation and demanding arbitrary coherence of that choice.

## 4. Declaration-level provenance and limits

| Declaration group | Classification | Scope |
| --- | --- | --- |
| observations: ObsFibre, obs_contract, local_right/left | Standard singleton contraction applied locally | Entire tuple, not global function equality |
| observations: DepFunext, pi_contr | Standard, explicit assumption | Outer function extensionality is an argument; not derived or used by the Π closure theorem above |
| local_boundary: image_coherence, bridge_back_natural/repath | Standard transport reasoning and local auxiliary | Explicit path coherence; not UIP |
| backward_specs: sigma_path, sigma_contr, over_fibre, backward_obs_fibre_contr, id_eqv | Standard dependent equivalence/fibre mathematics reconstructed | Outer equality throughout |
| backward_specs: point_eqv | Local alternative relative-equivalence proof | Retains forward map at image endpoints |
| forward_specs and backward_specs: right/left specs and section extraction, id_compare_at | Local comparison specialisation | No exact counterpart identified in inspected upstream passages |
| compatible_sections: tuple and crossing lemmas; hereditary_inhabitance: bridge_spec and section theorem | Local dependent-section development | Requires coherent local contraction, chosen section; actual arbitrary endpoint witnesses |
| weak_compatible_sections: spec, choice, representation and hereditary theorem | Local generalisation | Requires coherent hereditary local tuples, not mere inhabitance |
| hereditary_assembly: hereditary_sigma/pi and pi_bridge_eqv | Local closure for hereditary predicate; adapted upstream bridge representation | Domain need not be inhabited/fibrant for hereditary_pi |
| fibrant_slices: both slice presentations and hereditary theorems | Local abstraction of fibrant-relation alignment | Not outer contraction, requires higher fibrancy of relation |
| fibrant_sigma: state, lifts, child, presentation, fibrant_sigma/pair/inputs | Adapted upstream closure theorem | Componentwise lifts; shared interpreter |
| fibrant_pi: state, lifts, child, presentation, fibrant_pi | Adapted upstream closure theorem | Complete related-input slices and fibrant output fibres |
| section_lifts: section_right/left, boundary representations, rep_right/left_at | Local conditional constructions | Outer-contractible input slices for section lifts; full fibrewise representations to retain given endpoint |

These are provenance classifications, not a novelty verdict. Local does not mean unpublished or original. The shared interpreter is a useful factorization of proofs, but no proof of metatheoretic productivity, native computation, or witness equality with upstream is claimed. None establishes arbitrary outer function extensionality or the unresolved uniform comparison lifts.

Next: audit direct_forward/direct_backward and forward/backward observation assembly, distinguish retraction from equivalence and exact eta requirements; then inspect the generic counterexamples to section lifting and projection reconstruction against their claimed specialized consequences. Full import graph and transitive axiom audit still outstanding. No proof files changed.
