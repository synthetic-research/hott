# Upstream correspondence replacement and its intended bisimulation

9 December 2026. Direct source audit of [bisim.ny 878–1010](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L878-L1010) at pinned df1f9252820a218fca2dc90ac1dfc955e24c6689. Compare [earlier provenance correction](INDEXED-M-TYPES.md). No fresh upstream check, no new theorem.

## The change of representation

Lines 891–912: Br_𝕗eqv is inside a block comment, with incomplete clauses. The comment "Whoops! This is not true!" accompanies the .id.1 field. This is evidence of an abandoned direct graph-bridge attempt, not a formal counterexample or proof that every alternative is impossible.

Lines 916–942 define Br_isFibrant_corr(A0,A1,R), where A0,A1:Fib and R:A0.t→A1.t→Type. It represents a fibrancy bridge using correspondence data without demanding the actual Br Type code. Ten fields: .trr.p and .trl.p carry the endpoint witness through existing-axis transport; .trr1 and .trl1 are fresh-direction maps on the underlying carriers; .liftr.p and .liftl.p retain both related input and output witnesses in the square R.2; .liftr1 and .liftl1 supply the fresh-direction relation witnesses. .id.p recurses on the pair of endpoint child Fib objects with relative relation (a02,a12)↦R.2 a02 a12 a20 a21. .id1 gives isFibrant(R a0 a1) for each ordinary endpoint pair. Distinguish .id.p recursion into the same correspondence codata from .id1 landing in the original isFibrant type. The declaration has no visible hole markers, but not independently checked here.

## The unfinished comparison

Lines 946–991 define Br_Br_isFibrant(A0,A1,A2t,R,e,A2f,Rf), comparing an actual fibrancy bridge A2f over A2t:Br Type with correspondence structure Rf under pointwise outer equivalences e(a0,a1):A2t a0 a1 ≅ R a0 a1.

| Field | Source status and meaning |
| --- | --- |
| .trr.p (952–956) | Written type: inverse e.0 on given R.0 witness, apply existing-axis transport of A2f, forward e.1, compare to Rf transport by outer eq |
| .trr1 (957) | Written type: pointwise outer equality of fresh right maps |
| .liftr.p (958) | Hole in result type |
| .liftr1 (959–962) | Written dependent equality over .trr1, comparing witness sent forward through e and Rf witness |
| .trl.p, .trl1, .liftl.p, .liftl1 (963–966) | Four holes in field types |
| .id.p (967–987) | Written recursive field: take child endpoints, inverse e on boundary witnesses, swap axes of A2t.2, compose sym_eqv′ with Id_eqv to align full relative fibre, pass A2f.id.2 and Rf.id.1 as children |
| .id1 (988–991) | Written field: isFibrant_iso comparing the child fibrancy structures under e |

Five incomplete field types, not five independently proved obligations or merely missing inhabitants. Written types are not an accepted declaration until checked. The higher recursive comparison uses the entire relative relation and symmetry correction, not merely pointwise first projections.

Lines 993–1010 propose a further bridging HCT over sums of parametrized HCTs. Parameters Γ, family ∂, code family B, map f from codes to correspondences, nonrecursive destructors and recursive destructors commuting with f, and a pointwise-isomorphism bisimulation from Bγ to ∂γ→Type. The stated goal is a bisimulation from Br Fib to the sum of Br_isFibrant_corr, so one can unroll into Fib-valued correspondences and recursively related fibrancy structure. This paragraph is a plan in a comment, not a formal theorem.

## What local code establishes

[fibrancy_transfer.ny](../fibrancy/foundations/fibrancy_transfer.ny) reproduces the five-field isFibrant_iso signature via FibrancyComparisonWithBridgeEquiv and completes the earlier transfer comparison. [forward.ny](../fibrancy/comparison/forward.ny) uses an actual state bridge and full witness pair, not a replacement of Br Type by arbitrary correspondence. [boundary_rep.ny](../fibrancy/boundary/boundary_rep.ny) retains full outer equivalences of fibres (Rep) separately from forward-only maps (FamMap). [closed_lift_presentation.ny](../fibrancy/boundary/closed_lift_presentation.ny) gives an interpreter with right/left one-sided operations and next full fibre representation; its recursive call composes supplied representation with bridge_equiv. [diagonal_lifts.ny](../fibrancy/comparison/diagonal_lifts.ny) proves mutual maps between one-sided lift criterion and specialized ComparisonBisimulation, not inhabitants of either. The local interpreter's full-fibre representation is mathematically related in spirit to the upstream parametrized bridge plan, but no map identifies their hypotheses or conclusions. It neither implements Br_isFibrant_corr nor completes Br_Br_isFibrant, and no link from that proposed generalization to native universe computation has been established. Preserve the distinction between adaptation, local conditional result and upstream open plan.
