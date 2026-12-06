# Checkpoint XXVII — recursive comparison coherence and endpoint-code replacement

## Question and result

XXVI established identity-comparison cancellation and rebasing, but the composed boundary codes were not judgmentally the independently prescribed ones. Its negative whole-code judgmental unit probe remains valid. Here we solve this specific code-alignment problem using the actual recursive observations, without assuming outer equality of codata or adding an extensionality axiom.

## Complete local cancellation

comparison/cancellation_coherence.ny uses outer path induction on full dependent code tuples. Both forward cancellation triangles identify the complete proof pair obtained by postcomposition with the prescribed second proof pair. The reverse triangles similarly recover the prescribed first proof pair after precomposition; the actual image map on the dependent source pair and the encode/decode roundtrip are accounted for explicitly. These laws work at arbitrary nondegenerate comparison bridges, including the specified equivalence and its inverse data.

## Recursive observation relation

comparison/code_observations.ny fixes all mathematical data in CodeState: A, B, their equivalence, and both fibrancy witnesses. CodeObsEq relates two FibIso codes over this same state by equalities of the complete right and left local proof pairs and recursively related identity observations at the actual child state. Reflexivity, inverse and composition are constructed. The forward and reverse cancellation laws and both unit laws are constructed recursively in CodeObsEq, not as outer equalities of whole codes.

The reverse child is aligned using contraction of the complete inverse-input fibres. The auxiliary common_target_child_path is an outer equality of the two actual identity-comparison codes, with fixed codomain. In pre_cancel_obs_at the equality is oriented from the canonical expression to a variable comparison code, and eliminated before recursion. The initial opposite orientation failed the dependent match; the corrected orientation avoids transporting a recursive result between mismatched child types.

## Replacement of an actual code bridge

comparison/code_boundary_rebase.ny defines replace_code_bridge. Given a bridge s2 between states s0 and s1, a code bridge w between u0 and u1, and CodeObsEq witnesses relating each ui to the prescribed vi at the corresponding state, it constructs a code bridge over exactly s2 between v0 and v1.

The five present methods are copied from w. The fresh transport and lift methods use tr2 on complete dependent proof pairs, along the specified endpoint equalities. The fresh identity method recurses directly on the actual child code bridge and corresponding observational equalities. No outer equality of the whole endpoint codes is required. code_obs_bridge in particular realizes CodeObsEq by an actual code bridge over the degenerate state bridge.

post_cancel_relative and pre_cancel_relative combine this construction with the previous relative composition. Given the relative identity comparison whose endpoint codes are the actual cancellations, they restore the independently prescribed endpoint codes of the desired relative comparison. This addresses the composition-boundary problem, not the existence of that required identity comparison.

## Full fibres and arbitrary boundary depth

comparison/relative_code_patch.ny retains the original first fibrancy witnesses and the full relative first bridge, replacing just the comparison codes. Both forward and backward patch maps preserve the entire first-projection map by conversion. Applying map_n and map_compose_n gives the corresponding outer map equalities at arbitrary additional boundary depth. The output at those depths is the compatible image of the supplied patch data; the theorem does not assert simultaneous arbitrary substitutions on all faces without coherence.

tests/code_patch_probes.ny checks five reflexivity laws: complete present right and left pairs, actual present child code, and forward/backward first projection. It also checks actual pre- and post-unit bridges and postcomposition at an arbitrary relative bridge followed by restoration of its exact original endpoints.

## Verification and limitations

Previous XXVI CI run 47562237340 succeeded (120 registered cases). All five new positive modules were formatted with the pinned Narya 900e3a04 and checked together in source-only mode with exit status zero and no error, bug, axiom or hole diagnostics. All five committed Git blob hashes match the locally checked formatted bytes. The compiler SHA-256 is aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d. There are now 125 registered cases. No existing mathematical source or historical evidence is altered.

Remaining task: construct the compatible relative identity-comparison data along the actual hereditarily inhabited input slices, with the fixed opposite first witness and the specified cancellation endpoint codes. This checkpoint neither establishes that existence nor supplies full fixed-opposite transport or diagonal comparison lifts. No stronger generic obstruction under Total input-slice hypotheses is established here. Independent positivity, productivity, termination and consistency remain open.

Reproduction from fibrancy/:

    narya -parametric -direction p,rel,Br -no-reformat -source-only -no-write-compiled -v comparison/cancellation_coherence.ny comparison/code_observations.ny comparison/code_boundary_rebase.ny comparison/relative_code_patch.ny tests/code_patch_probes.ny
