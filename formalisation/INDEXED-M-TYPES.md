# Indexed M-types and the upstream comparison problem

Audit at [d8f18fa](https://github.com/synthetic-research/hott/tree/d8f18fae1b5869c7cf77cf6726aedb6a0a9ffcc53074c5909096ba7368904025). All ten files in obstruction/tests inspected, with the original [technical note](../obstruction/TECHNICAL-NOTE.md), historical results and current test manifest. Upstream [bisim.ny](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny) at df1f9252820a218fca2dc90ac1dfc955e24c6689, lines 149–157, 540–548, 716–836 and 839–877, directly inspected. No fresh compiler run, soundness theorem, comprehensive novelty search or proof changes.

## 1. Exact proposal

An indexed M specification has index type R, labels A(r), branches B(r,a), and next index k(r,a,b). M(s,r) observes recv:A(r) and send(b):M(s,k(r,recv,b)). A specification correspondence relates indices, labels, branches and transitions. The comparison M-type has indices (r0,r1,r2,x0,x1), observes a label relation witness, and its branches range over the TOTAL type of pairs of branches with a relation witness. A comparison must recurse at every such triple, not merely a selected partner.

The local M_spec, M, M_spec_corr and corr_M_spec reproduce the upstream definitions modulo aliases. The raw isBisim in hereditary.ny matches upstream lines 149–157. Local M_spec_isBisim adds the index isBisim field commented out upstream; deleting this extra field makes the upstream premise from the local premise. Thus an inhabitant of the upstream proposed signature supplies the local IndexedBisimulationPrinciple, not conversely by this argument. The local IndexedForwardLifting forgets all but the forward map and its comparison witness. The upstream source has holes in M_bisim, and no claim of a completed theorem is made.

## 2. Non-indexed criterion

For fixed B,C and R:B→C→Type, Tree B B and Tree B C share label type B. Compare requires outer equality of labels, plus a child for each related branch pair and relation witness. The source tree expose(b) has root label b and each child d labelled d. A putative forward comparison gives g(c)=target.send(c).recv and, for every r:R(b,c), an outer path g(c)=b. Composing the inverses of these paths yields b=b' whenever b and b' both relate to c. No coinductive extensionality, global B inhabitant, or witness uniqueness is needed.

Conversely, suppose a backward selection s:C→B and λ(c):R(s(c),c) is supplied, as well as uniqueness of source partners. Reindex the tree recursively at s(c). Each child comparison at arbitrary b,c,r uses uniqueness to cast the recursively selected child comparison along s(c)=b, via cast_source. The maps necessary and sufficient_selected establish mutual derivability of TreeForward and UniqueSourcePartners under the selected-witness premise. No inverse laws. Productivity of the recursive comparison underneath the identity eliminator is not independently established. The argument does not extend automatically to arbitrary dependent indexed transitions that depend on the relation witness itself.

## 3. Indexed consequences

Instantiate both index types and index relation with Unit; labels B on both sides with strict outer equality as relation; branches B,C with arbitrary R and raw isBisim. All transitions constant. diagonal_bisim supplies label bisimulation using outer singleton contractions; ibisim supplies the added index premise. In forward_collision the actual comparison M child at ((b,c),r) exposes exactly the path from the non-indexed proof. Hence even IndexedForwardLifting implies uniqueness of source partners for ALL raw higher bisimulations.

reverse_bisim reverses direction at each recursive relative fibre; applying the same forward collision gives uniqueness of target partners. forward_inverse builds outer gf~id and fg~id from the selected lift witnesses. This is quasi-inverse data, not a proved coherent equivalence structure in this suite. support_to_graph and graph_to_support for the full indexed premise give maps between R(b,c) and eq(f(b),c), with no inverse laws or witness uniqueness. contr_from_hereditary_forward gives outer contractibility from hereditary inhabitance by applying collision to the constant Unit relation to Unit, using all_bisim. This is conditional on the proposed principle.

## 4. Modal refutation, not nonmodal impossibility

K=Sharp Bool has k0,k1 carrying different Boolean constructors; its raw bridges are empty records. hereditary_k and hereditary_unit give all_bisim for constant Unit correspondence. The label bisimulation is diagonal_bisim K, not an assumed outer equality between the distinct points. sharp_ap requires crisp x,y and p, and separates via Boolean constructor discrimination. no_crisp_forward and no_crisp_indexed have a crisp premise and return Empty. There is no unrestricted projection K→Bool in the proof. negative.ny is separately a conversion rejection of rfl, not the internal refutation itself.

A sound interpretation of the relevant nonmodal calculus in the modal extension, respecting these constructions and crisp closed terms, has not been proved. Do not infer a nonmodal syntactic impossibility from this modal counterexample alone. The full experimental calculus has unchecked recursion and Type:Type; checker acceptance is not soundness. No conclusion about HOTT universe fibrancy follows.

## 5. Declaration groups and provenance

| Module | Principal declarations | Provenance / scope |
| --- | --- | --- |
| outer_fragment | eq, cat, inv | Upstream inductive outer identity fragment |
| branch_collision | branch_collision | Standard outer path composition |
| tree_collision | Tree, Compare, expose, tree_collision | Elementary logical-relation obstruction specialised to trees |
| hereditary | Contr, Hereditary, contr_bridge, hereditary_from_contr, all_bisim | Local generic constructions; raw isBisim reproduces upstream |
| outer11 | contr_pair_bridge, Outer11, outer11_bridge, bisim_outer11, diagonal11, diagonal_bisim | Outer contraction adaptation of upstream one-to-one correspondence mechanism; diagonal singleton contractions standard |
| indexed | specification and correspondence, IndexedBisimulationPrinciple, IndexedForwardLifting, plain_bisim, forward_collision, indexed_collision_right, collapse_bisim, contr_from_hereditary, support_to_graph, graph_to_support | Upstream signatures plus local specialization and conditional consequences |
| selected_branch_criterion | reindex_tree, cast_source, reindex_lift, necessary, sufficient_selected, reverse_bisim, unique_right_partner, forward_inverse, contr_from_hereditary_forward | Standard reindexing and local exact criterion; forward-only consequences |
| modal | Sharp, K, hereditary_k, counter_bisim, separate_crisp, no_crisp_lift/generic/componentwise | Modal calibration and conditional internal refutations |
| indexed_modal | no_crisp_indexed, no_crisp_forward | Local application to proposed signature |
| negative | bad | Expected rejection of reflexivity, not a theorem |

Potential contribution: the application to the exact higher indexed proposal with actual raw higher bisimulation and a crisp modal refutation. Elementary branch collision and reindexing do not constitute novelty claims. Need independent soundness/productivity, related-work search and accurate upstream historical attribution before publication.

## 6. Evidence reconciliation

Archived obstruction/results.json: seven invocations, six accept and one expected rejection, all matched. Archive uses historical names total.ny and repair.ny, and older declaration names (Total, Claim, ForwardClaim, etc.); current manifest has hereditary.ny and selected_branch_criterion.ny and ten entries (nine expected accept, one reject). Current source inspection does not establish byte identity with archived sources. Preserve both counts and evidence types. No fresh execution.

## 7. Provenance correction: the principal comparison predicate

Upstream [isFibrant_iso](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L839-L877) matches all five local FibrancyComparisonWithBridgeEquiv fields with Id_eqv supplied as N. In particular the two transport equalities, dependent lift equalities using those paths, and recursive child at e.fro(b0),e.fro(b1) are already in upstream. Local forward_comparison completes the unfinished isFibrant_iso_eqv with compare_lift and half-adjoint triangle, and adapts the same first transport clause and recursive call. The target ComparisonBisimulation is the quantified form of upstream isBisim_isFibrant_iso, with the local relative-equivalence choice. This is a correction to earlier notes that only examined Narya's hct-hott source excerpts and classified the predicate as local. It is not a proof that distinct implementations of Id_eqv are equal or that the two resulting predicate families are equivalent. The source itself explicitly distinguishes the failed direct Br-isFibrant approach and the proposed Br_isFibrant_corr/Br_Br_isFibrant comparison, whose unfinished fields merit further source-specific reading. Our conditional boundary criteria address this adapted target, not an original formulation of the upstream problem. No implication to native computational universe transport established.

## 8. Remaining consolidation

The result ledger has been updated with this correction. A checkout attempt in the execution runtime failed to resolve github.com; full import-graph generation remains outstanding. The connected API was sufficient to audit these ten files, not to perform a complete proof recheck. Do not restart speculative research. Next: use an actual checkout to run the inventory and pinned checks, audit remaining upstream Br_isFibrant_corr and the precise relation of weak and strong criteria, and fill remaining general literature gaps (multimodal semantics, universe-level ordering, non-Shulman computational identity theories).

## Literature follow-up: preservation versus total lifting (9 December 2026)

See [relation-lifting comparison](../literature/relation-lifting-comparison.md). The universal related-input condition is standard logical-relation structure. Abstraction theorems relate already specified interpretations of a well-typed term; they do not assert arbitrary forward totality of the induced exponential relation. The set-level analogy to the collision is factorization through a collapsing map with a strictly discriminating output. Strong transition-system bisimulation using powerset lifting allows existential successor matching, unlike the proposed universal branch comparison. Neither observation establishes publication novelty or an impossibility theorem for nonmodal higher codata. No new theorem or source change.

### Categorical relation lifting follow-up

Kurz–Velebil's fixed-functor coinduction theorem (weak pullback preservation and existence of a final coalgebra) is not the proposed change-of-specification lifting theorem. Johann–Sojakova's graph lemma and conditional final coalgebra statement concern face/degeneracy-preserving functors in suitably structured System F models. Their exact premises are recorded in [the literature comparison](../literature/relation-lifting-comparison.md). No implication to IndexedForwardLifting has been established. The earlier modal refutation and nonmodal gap are unchanged.

## Upstream correspondence follow-up (9 December 2026)

[Upstream correspondence audit](UPSTREAM-CORRESPONDENCE.md) now directly examines bisim.ny lines 878–1010, including the commented-out Br_𝕗eqv, Br_isFibrant_corr, the five incomplete comparison fields of Br_Br_isFibrant and the proposed parameterized bridging HCT. The local tower criterion does not implement or establish the latter. See [verification audit](VERIFICATION-2026-12-09.md) for successful current-manifest CI evidence; no independent local run.

## Ordinary proof development

See [finite-word and indexed lifting](../obstruction/ORDINARY-LIFTING.md) for a proof independent of unchecked Narya corecursion in the non-indexed case, and a sufficient ordinary indexed forward-lift condition (contraction of complete backward branch-witness fibres, with selected labels and ordinary indexed final coalgebras). See [explicit presheaf obstruction](../obstruction/PRESHEAF-COUNTEREXAMPLE.md) for a concrete semantic instance with two outer-distinct points, terminal relative bridges, and no ordinary forward lift. This strengthens the semantic motivation, not the modal-to-nonmodal syntactic result. Full higher-codata interpretation and independent mechanization remain open.

## Higher repair follow-up

[Higher lifting](../obstruction/HIGHER-LIFTING.md) distinguishes coherent relative full-pair contraction from isolated endpoint contractions and supplies a semantic theorem for complete boundary lifting. Reopened upstream bisim.ny 540–715: the two encode/decode round trips of Id_𝕄_iso rely on axioms 𝕄_ext and refl_𝕄_ext. They must not be attributed to the local axiom-free source or silently assumed in a native repair. The semantic proof uses ordinary finality instead. The raw label premise is not shown to imply its stronger mono-lifting premise, and higher coherent selection is not established. No change to checker sources.

[Ordered/equivariant label audit](../obstruction/ORDERED-AND-EQUIVARIANT.md) shows that ordered relative boundary choices can fail quotient-boundary lifting even if natural in unmarked parameters. In classical semicartesian presheaves, the previous theorem's mono premise is exactly quotient-boundary lifting for all stabilizers. This is a statement about the explicit semantic interface; no native syntax soundness or impossibility claim.

[Ordered preservation](../obstruction/ORDERED-M-TYPE-PRESERVATION.md) now provides a repaired semantic comparison theorem retaining the explicit ordered label interface without imposing equivariance. Its complete branch projections must be isomorphisms; raw branch isBisim is still insufficient. The marked child-domain lemma makes all recursive finite extensions natural, and the limit yields the corresponding higher ordered interface. No native soundness or full higher-codata translation proved.

[isBisim semantics](../obstruction/ISBISIM-SEMANTICS.md) now models the specific five-field signature by a positive right-adjoint endofunctor and identifies its terms with ordered matching sections. Ordinary actual relative M-type codes are interpreted by finite unfolding, giving extensional encode/decode and validity of the upstream extensionality axioms in this setting only. Repaired lifting yields a semantic H-term; native full-rule soundness and intensional axiom elimination remain open.

[Consolidated manuscript](../obstruction/MANUSCRIPT.md) gives precise shared hypotheses for the negative and repaired positive theorems, including actual-span realization. [Audit](../obstruction/MANUSCRIPT-AUDIT.md) records limitations and finite executable counterexample checks. No new native declarations.
