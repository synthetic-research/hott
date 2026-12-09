# Principal mathematical declarations

Documentary audit at [21b4858c4aa5](https://github.com/synthetic-research/hott/tree/21b4858c4aa589d074a9e09db1b0f706d5c5a4480115cc0cb950df0e73ccbb97). This is a source-level reading, not a new proof increment or a fresh checker run. The principal declarations were reopened in diagonal_lifts, comparison_tower, boundary_tower, boundary_rep, tower_lifts, uniform_selection, hereditary_criterion, hereditary_inhabitance, inner_criterion, outer_criterion, forward, backward, hereditary_presentation and closed_lift_presentation. Some longer modules were inspected through selected signatures. Source provenance of isFibrant and forward_transfer follows the earlier pinned upstream comparison. No global novelty claim is made.

## Foundations and vocabulary

| Declaration / source | Meaning | Provenance and scope |
| --- | --- | --- |
| [isFibrant, forward_transfer](../fibrancy/foundations/fibrancy_transfer.ny) | Five dimension-one fields; transfer of fibrancy along outer Eqv | Reproduction of upstream signature; adaptation of upstream 𝕗eqv, see [source comparison](../literature/shulman/higher-codata.md) |
| [isBisim](../fibrancy/comparison/outer_criterion.ny) | Four ordinary transport/lift fields and a dimension-one recursive field, relating raw relative bridges | Local formulation of a literature-inspired notion; not identified with native HOTT universe identity |
| [Hereditary](../fibrancy/boundary/hereditary_inhabitance.ny) | A centre and a dimension-one field producing hereditary inhabitance of each relative bridge fibre | Local higher-codata predicate; no outer contraction asserted |
| [Family, boundary_family, boundary_n](../fibrancy/boundary/boundary_tower.ny) | Iterate arbitrary prescribed boundaries | Local generic construction |
| [Rep, rep_boundary, rep_n, pull_fill_n](../fibrancy/boundary/boundary_rep.ny) | Change base and transport entire fibres by outer equivalence; iterate this representation | Local generic construction; not merely observation projection |
| [ClosedPresentation](../fibrancy/boundary/hereditary_presentation.ny) | Chosen inhabitant and next relative-fibre representation | Local generic conditional input |
| [ClosedLiftPresentation, fibrant_presented_over](../fibrancy/boundary/closed_lift_presentation.ny) | Chosen opposite endpoint plus lift in either direction, and full next-fibre equivalence for arbitrary endpoints; interprets these data as fibrancy | Local generic conditional construction; not proof of existence of input |

For G=(S,T), BoundaryBase G contains s0,s1:S, p:Br S s0 s1, u0:T(s0), u1:T(s1). BoundaryFibre G is the type of relative bridges over p from u0 to u1. Iteration starts at G, and boundary_n (suc n) G = boundary_family (boundary_n n G). AllFillers G quantifies over every n and every boundary state. LiftOps instead takes one endpoint witness and supplies the other endpoint and a bridge. No extra equality of arbitrary prescribed endpoint witnesses is implied by LiftOps alone.

## Specialisation

- [ForwardState and ForwardFibre](../fibrancy/comparison/forward.ny) and [BackwardState and BackwardFibre](../fibrancy/comparison/backward.ny) are the specialised comparison families.
- [ForwardFamily and BackwardFamily](../fibrancy/comparison/comparison_tower.ny) assemble those as generic Family values.
- [forward_centre, backward_centre, forward_inner, backward_inner](../fibrancy/comparison/inner_criterion.ny) provide centres and inner contractions, using the checked single-boundary constructions fill_forward_boundary and fill_backward_boundary. This is a statement about inner bridges, not outer equality.
- [ComparisonHereditary11](../fibrancy/comparison/hereditary_criterion.ny) asks for hereditary inhabitants of both partner families. Its maps to and from isBisim are explicit, without asserted inverse laws.
- [ComparisonOuter11](../fibrancy/comparison/outer_criterion.ny) asks for outer contractibility of the partner families. The source gives a sufficient route to bisimulation. Do not treat this stronger condition as necessary.

## Principal results and actual call path

The statement ComparisonDiagonalLifts in [diagonal_lifts.ny](../fibrancy/comparison/diagonal_lifts.ny) supplies a LiftOps for each common dimension n on each specialised family. The result ComparisonBisimulation in [comparison_tower.ny](../fibrancy/comparison/comparison_tower.ny) asks for isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e) for all A,B and outer Eqv e.

Forward:

1. diagonal_comparison_bisim invokes diagonal_tower_lifts for both families; dim_bridge_elim eliminates the bridge of the dimension index, not arbitrary base or witness data.
2. tower_lifts_to_bisim in [tower_lifts.ny](../fibrancy/comparison/tower_lifts.ny) supplies forward_presented_fibrant and backward_presented_fibrant at depth zero.
3. Their presentations use the supplied lifts for .right.p and .left.p, and tower_next for .next.p. tower_next_at represents a relative fibre at a common index by the successor boundary state with identity equivalence, using dim_bridge_elim for variable indices.
4. fibrant_presented interprets the higher presentation; fibrant_presented_over carries the representation equivalence into the recursive state.
5. comparison_bisim_from_fibre_fibrancy in inner_criterion uses comparison_hereditary11_from_fibre_fibrancy, the inner contractions and hereditary_from_inner_contr, then comparison_bisim_from_hereditary11.

Reverse:

1. diagonal_comparison_from_bisim calls fillers_from_comparison_bisim.
2. That obtains hereditary partner fibres via comparison_hereditary11_from_bisim, then all_fillers_from_hereditary.
3. boundary_hereditary_n iterates the recursive relative-fibre field; projection of its centre supplies the prescribed filler.
4. diagonal_from_fillers applies lifts_from_two_depths at n and suc n: choose the opposite endpoint with the first filler and fill its given boundary using the next filler.

Result: maps both ways, not an asserted equivalence of witness types, no unconditional inhabitants. These are local derived results (novelty not established). The forward path depends on specialised inner contractions and generic conditional constructions; the reverse path depends on hereditary inhabitance. Neither path is a theorem connecting the criterion to native computational universe transport.

## Organisation without source migration

- Source reconstructions/adaptations: begin with the upstream fibrancy signature and transfer, then audit the outer equality, equivalence and contraction infrastructure against pinned sources.
- Generic mathematics: the relative boundary and representation constructions, hereditary predicate and presentation interpreters.
- Specialised mathematics: the comparison families, their contractions, conditional criteria and explicit finite-dimensional fills.
- Counterexamples: preserve exact hypotheses, equality and modal modes, and distinguish a rejected term from an internal refutation.
- Computational probes: retain expected accept/reject metadata independently of mathematical provenance.
- Historical investigations: keep alternative constructions and checkpoint scripts with their original contexts. Unused import paths do not imply redundant or false mathematics.

These are roles of declarations, not mandatory directory boundaries. One module can contain several roles. The next audit should trace the outer-fragment declarations and build a per-declaration ledger with evidence, exact assumptions and upstream counterparts. Do not mark any result source-faithful solely on analogy.

## Inventory status and reproduction

The tracked tree contains 191 Narya paths, but the complete source-content scan failed at the connector tool-call limit. No new total import-edge count or complete closure is reported. [The historical dependency audit](../fibrancy/DEPENDENCIES.md) remains explicitly historical.

Run from a checkout with Python 3:

    python3 formalisation/audit_sources.py --ref HEAD --out /tmp/hott-audit

This reads tracked Narya blobs at the named revision, not working-tree files, and emits summary.json, imports.tsv and declarations.tsv. The script has not been executed against the checkout in this session. It is a conservative lexical inventory, not a proof checker, and cannot establish logical necessity of imports or determine provenance automatically. Verify warnings and compare the principal closure to the earlier audit before recording results. No new proof increment authorised.


## Provenance correction (9 December 2026)

Direct comparison with [bisim.ny, lines 839–877](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L839-L877) identifies isFibrant_iso as the upstream counterpart of FibrancyComparisonWithBridgeEquiv instantiated with Id_eqv, isFibrant_iso_eqv as the unfinished counterpart of forward_comparison, and isBisim_isFibrant_iso as the unfinished counterpart of ComparisonBisimulation. The five fields match modulo notation, the explicit relative-equivalence parameter, and its chosen implementation. The local forward comparison completes the missing lift/path-algebra fields; its first transport clause and recursive structure follow upstream. Equality/equivalence of the predicates instantiated with distinct relative equivalence proofs has not been established. This supersedes the earlier limited-source classification of the predicate as local. The specialised supporting constructions and conditional reductions still require separate provenance and novelty audits. See [comparison and indexed M-type audit](INDEXED-M-TYPES.md).

## Assumption follow-up (9 December 2026)

[Principal assumptions](PRINCIPAL-ASSUMPTIONS.md) distinguishes ordinary intensional outer identity, coherent higher action and matching, function/record conversion, symmetry, dimension induction, higher comatching/corecursion and universe size. The two directed maps have the explicit hypotheses already recorded here; alternative imported eta and outer-contractibility criteria are not automatically premises of the selected route. The audit does not establish minimal transitive declaration dependencies or metatheory. No new proof increment.
