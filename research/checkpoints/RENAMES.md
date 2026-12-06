# Renamed files and definitions

The vocabulary was revised after checkpoint XXX, and checkpoints XXXI–XXXVI,
written in the earlier vocabulary, adopted it afterwards. A naming review of
checkpoints XXXI–XXXVII then renamed some of their definitions and files again,
and replaced definitions repeated in several files by one shared definition.
Checkpoint XXXVIII's realisation definitions, and the file of its realisation
obstruction, were later respelt in UK spelling, and the research vocabulary
was then made plainer: prescribed became given, present (axis) existing,
actual witness, residual remaining, and the clause machine's generate and
reuse states canonical and witness.
This list is generated from [rename-map.tsv](rename-map.tsv) and
[file-map.tsv](file-map.tsv), which are the authoritative record: each renamed
definition, constructor and field under the file that defined it before the rename,
and each renamed file. A name or file renamed twice is listed under both
earlier names, each with its current name, so that notes in either vocabulary
can be looked up. Names and files not listed kept their names.

## Files

| Original path | Current path |
| --- | --- |
| fibrancy/boundary/endpoint_request.ny | fibrancy/boundary/given_endpoints.ny |
| fibrancy/boundary/generic_local.ny | fibrancy/boundary/compatible_sections.ny |
| fibrancy/boundary/prescribed_bridge.ny | fibrancy/boundary/given_bridge.ny |
| fibrancy/boundary/prescribed_endpoints.ny | fibrancy/boundary/given_endpoints.ny |
| fibrancy/boundary/present_axis_seeds.ny | fibrancy/boundary/existing_axis_seeds.ny |
| fibrancy/boundary/relative_rebase.ny | fibrancy/boundary/fixed_endpoint_transport.ny |
| fibrancy/boundary/retract_total.ny | fibrancy/boundary/hereditary_retract.ny |
| fibrancy/boundary/split_rebase.ny | fibrancy/boundary/split_lifts.ny |
| fibrancy/boundary/total_assembly.ny | fibrancy/boundary/hereditary_assembly.ny |
| fibrancy/boundary/total_presentation.ny | fibrancy/boundary/hereditary_presentation.ny |
| fibrancy/boundary/twin_boundary.ny | fibrancy/boundary/fibrewise_self_product.ny |
| fibrancy/boundary/uniform_local.ny | fibrancy/boundary/hereditary_inhabitance.ny |
| fibrancy/boundary/weak_local.ny | fibrancy/boundary/weak_compatible_sections.ny |
| fibrancy/comparison/abstract_back_alignment.ny | fibrancy/comparison/abstract_backward_alignment.ny |
| fibrancy/comparison/abstract_back_bridge.ny | fibrancy/comparison/abstract_backward_bridge.ny |
| fibrancy/comparison/abstract_back_cube.ny | fibrancy/comparison/abstract_backward_cube.ny |
| fibrancy/comparison/abstract_back_family.ny | fibrancy/comparison/abstract_backward_family.ny |
| fibrancy/comparison/abstract_back_grid.ny | fibrancy/comparison/abstract_backward_grid.ny |
| fibrancy/comparison/abstract_back_square.ny | fibrancy/comparison/abstract_backward_square.ny |
| fibrancy/comparison/abstract_back_transfer.ny | fibrancy/comparison/abstract_backward_transfer.ny |
| fibrancy/comparison/abstract_bridge.ny | fibrancy/comparison/abstract_forward_bridge.ny |
| fibrancy/comparison/abstract_cube.ny | fibrancy/comparison/abstract_forward_cube.ny |
| fibrancy/comparison/abstract_next_family.ny | fibrancy/comparison/abstract_forward_family.ny |
| fibrancy/comparison/abstract_next_transfer.ny | fibrancy/comparison/abstract_forward_transfer.ny |
| fibrancy/comparison/abstract_present_seeds.ny | fibrancy/comparison/abstract_existing_seeds.ny |
| fibrancy/comparison/abstract_square.ny | fibrancy/comparison/abstract_forward_square.ny |
| fibrancy/comparison/back_transfer.ny | fibrancy/comparison/backward_transfer.ny |
| fibrancy/comparison/backward_step.ny | fibrancy/comparison/backward.ny |
| fibrancy/comparison/backward_step_fibrant.ny | fibrancy/comparison/backward_observation_fibrant.ny |
| fibrancy/comparison/backward_step_rebase.ny | fibrancy/comparison/backward_observation_fixed_lifts.ny |
| fibrancy/comparison/calibration_tower.ny | fibrancy/comparison/identity_comparison_tower.ny |
| fibrancy/comparison/code_boundary_rebase.ny | fibrancy/comparison/comparison_endpoint_replacement.ny |
| fibrancy/comparison/code_observations.ny | fibrancy/comparison/comparison_observations.ny |
| fibrancy/comparison/comparison_rebase.ny | fibrancy/comparison/comparison_composition.ny |
| fibrancy/comparison/comparison_requests.ny | fibrancy/comparison/given_comparisons.ny |
| fibrancy/comparison/comparison_steps_uniform.ny | fibrancy/comparison/observation_families.ny |
| fibrancy/comparison/direct_back.ny | fibrancy/comparison/direct_backward.ny |
| fibrancy/comparison/direct_bridge.ny | fibrancy/comparison/direct_forward.ny |
| fibrancy/comparison/endpoint_patch.ny | fibrancy/comparison/endpoint_replacement.ny |
| fibrancy/comparison/endpoint_patch_tower.ny | fibrancy/comparison/endpoint_replacement_tower.ny |
| fibrancy/comparison/fibrancy_bridge_patch.ny | fibrancy/comparison/fibrancy_endpoint_replacement.ny |
| fibrancy/comparison/fibre_step.ny | fibrancy/comparison/forward.ny |
| fibrancy/comparison/forward_step_fibrant.ny | fibrancy/comparison/forward_observation_fibrant.ny |
| fibrancy/comparison/forward_step_lifts.ny | fibrancy/comparison/forward_observation_lifts.ny |
| fibrancy/comparison/forward_step_rebase.ny | fibrancy/comparison/forward_observation_fixed_lifts.ny |
| fibrancy/comparison/fresh_reverse_alignment.ny | fibrancy/comparison/fresh_backward_alignment.ny |
| fibrancy/comparison/guarded_present_crossings.ny | fibrancy/comparison/guarded_existing_crossings.ny |
| fibrancy/comparison/higher.ny | fibrancy/comparison/canonical_boundaries.ny |
| fibrancy/comparison/long_spec.ny | fibrancy/comparison/forward_specs.ny |
| fibrancy/comparison/native_identity_patch.ny | fibrancy/comparison/native_identity_replacement.ny |
| fibrancy/comparison/outer_unit_reduction.ny | fibrancy/comparison/replacement_unit_reduction.ny |
| fibrancy/comparison/prescribed_comparison_bridge.ny | fibrancy/comparison/given_comparison_bridge.ny |
| fibrancy/comparison/prescribed_comparisons.ny | fibrancy/comparison/given_comparisons.ny |
| fibrancy/comparison/rebase_tower.ny | fibrancy/comparison/identity_action_tower.ny |
| fibrancy/comparison/relative_calibration.ny | fibrancy/comparison/relative_identity_comparison.ny |
| fibrancy/comparison/relative_code_patch.ny | fibrancy/comparison/replacement_families.ny |
| fibrancy/comparison/reverse.ny | fibrancy/comparison/lift_alignment.ny |
| fibrancy/comparison/reverse_obs.ny | fibrancy/comparison/backward_specs.ny |
| fibrancy/comparison/reverse_selection_uniform.ny | fibrancy/comparison/backward_selection_uniform.ny |
| fibrancy/comparison/step_input_fibrancy.ny | fibrancy/comparison/observation_input_fibrancy.ny |
| fibrancy/comparison/total_criterion.ny | fibrancy/comparison/hereditary_criterion.ny |
| fibrancy/comparison/unit_reflection.ny | fibrancy/comparison/replacement_unit_injectivity.ny |
| fibrancy/examples/back_child_fill.ny | fibrancy/examples/backward_child_fill.ny |
| fibrancy/examples/back_cross_child.ny | fibrancy/examples/backward_cross_child.ny |
| fibrancy/examples/back_cross_selection.ny | fibrancy/examples/backward_cross_selection.ny |
| fibrancy/examples/back_direction_fill.ny | fibrancy/examples/backward_direction_fill.ny |
| fibrancy/examples/back_square_fill.ny | fibrancy/examples/backward_square_fill.ny |
| fibrancy/examples/back_square_selection.ny | fibrancy/examples/backward_square_selection.ny |
| fibrancy/examples/direction_fill.ny | fibrancy/examples/forward_direction_fill.ny |
| fibrancy/examples/square15.ny | fibrancy/examples/forward_square_fill.ny |
| fibrancy/foundations/bridge_iso.ny | fibrancy/foundations/bridge_equivalence.ny |
| fibrancy/foundations/inner_contract.ny | fibrancy/foundations/inner_contraction.ny |
| fibrancy/foundations/local.ny | fibrancy/foundations/dependent_equality.ny |
| fibrancy/foundations/transfer.ny | fibrancy/foundations/fibrancy_transfer.ny |
| fibrancy/obstructions/certificate_realization_gap.ny | fibrancy/obstructions/certificate_realisation_gap.ny |
| fibrancy/obstructions/fresh_root_probe.ny | fibrancy/obstructions/joint_projection_obstruction.ny |
| fibrancy/obstructions/observation_reflection.ny | fibrancy/obstructions/observation_injectivity.ny |
| fibrancy/obstructions/trace_reflection.ny | fibrancy/obstructions/trace_separation.ny |
| fibrancy/obstructions/weak_hereditary_square.ny | fibrancy/obstructions/bridge_selection_square.ny |
| fibrancy/obstructions/weak_total_square.ny | fibrancy/obstructions/bridge_selection_square.ny |
| fibrancy/tests/code_patch_probes.ny | fibrancy/tests/comparison_replacement_probes.ny |
| fibrancy/tests/comparison_tower_depths.ny | fibrancy/tests/comparison_tower_dimensions.ny |
| fibrancy/tests/negative_back_eta.ny | fibrancy/tests/negative_backward_eta.ny |
| fibrancy/tests/negative_eta.ny | fibrancy/tests/negative_forward_eta.ny |
| fibrancy/tests/negative_fib_copy_eta.ny | fibrancy/tests/negative_fibrancy_eta.ny |
| fibrancy/tests/negative_native_identity_patch.ny | fibrancy/tests/negative_native_identity_replacement.ny |
| fibrancy/tests/rebase_probes.ny | fibrancy/tests/comparison_composition_probes.ny |
| obstruction/tests/repair.ny | obstruction/tests/selected_branch_criterion.ny |
| obstruction/tests/total.ny | obstruction/tests/hereditary.ny |

## Definitions, constructors and fields

### fibrancy/boundary/boundary_tower.ny

| Original | Current |
| --- | --- |
| `AllTotal` | `AllHereditary` |
| `all_fillers_from_total` | `all_fillers_from_hereditary` |
| `boundary_total` | `boundary_hereditary` |
| `boundary_total_n` | `boundary_hereditary_n` |

### fibrancy/boundary/dependent_sections.ny

| Original | Current |
| --- | --- |
| `pair_rebase` | `pair_transport_eq` |

### fibrancy/boundary/endpoint_request.ny → fibrancy/boundary/given_endpoints.ny

| Original | Current |
| --- | --- |
| `FullWitness` | `TotalSpace` |
| `endpoint_request_apply` | `given_endpoint_apply` |
| `endpoint_request_base_path` | `given_endpoint_base_path` |
| `endpoint_request_exact` | `bridge_with_given_endpoints` |
| `endpoint_request_new_law` | `given_endpoint_new_law` |
| `endpoint_request_pack` | `given_endpoint_pack` |
| `endpoint_request_values` | `given_endpoint_values` |
| `full_action` | `total_space_map` |
| `full_align` | `total_space_align` |
| `full_map_path` | `total_space_map_path` |

### fibrancy/boundary/fibrant_domain.ny

| Original | Current |
| --- | --- |
| `domain_n` | `DomainAt` |
| `pack_domain` | `PackedDomain` |

### fibrancy/boundary/fibrant_slices.ny

| Original | Current |
| --- | --- |
| `slice_total` | `slice_hereditary` |
| `target_slice_total` | `target_slice_hereditary` |

### fibrancy/boundary/generic_local.ny → fibrancy/boundary/compatible_sections.ny

| Original | Current |
| --- | --- |
| `Actual` | `CompatibleSection` |
| `LocalSpec` | `SectionSpec` |
| `actual_tuple` | `compatible_section_tuple` |

### fibrancy/boundary/prescribed_endpoints.ny → fibrancy/boundary/given_endpoints.ny

| Original | Current |
| --- | --- |
| `bridge_with_prescribed_endpoints` | `bridge_with_given_endpoints` |
| `prescribed_endpoint_apply` | `given_endpoint_apply` |
| `prescribed_endpoint_base_path` | `given_endpoint_base_path` |
| `prescribed_endpoint_new_law` | `given_endpoint_new_law` |
| `prescribed_endpoint_pack` | `given_endpoint_pack` |
| `prescribed_endpoint_values` | `given_endpoint_values` |

### fibrancy/boundary/present_axis_seeds.ny → fibrancy/boundary/existing_axis_seeds.ny

| Original | Current |
| --- | --- |
| `PresentChild` | `ExistingChild` |
| `PresentObservation` | `ExistingObservation` |
| `present_axis_in` | `existing_axis_in` |
| `present_axis_out` | `existing_axis_out` |
| `present_axis_round` | `existing_axis_round` |
| `present_axis_round_back` | `existing_axis_round_back` |
| `present_cell` | `existing_cell` |
| `present_cell_actual` | `existing_cell_witness` |
| `present_cell_seed` | `existing_cell_seed` |
| `present_child_actual` | `existing_child_witness` |
| `present_child_observe_cell` | `existing_child_observe_cell` |
| `present_child_seed` | `existing_child_seed` |
| `present_cube_inner` | `existing_cube_inner` |
| `present_cube_middle` | `existing_cube_middle` |
| `present_observation_actual` | `existing_observation_witness` |
| `present_observation_seed` | `existing_observation_seed` |
| `present_observe_cell` | `existing_observe_cell` |

### fibrancy/boundary/relative_rebase.ny → fibrancy/boundary/fixed_endpoint_transport.ny

| Original | Current |
| --- | --- |
| `FixedRebase` | `FixedEndpointLift` |
| `FixedTransport` | `FixedEndpointTransport` |
| `LeftBoundary` | `FixedSourceBoundary` |
| `LeftRelative` | `FixedSourceFamily` |
| `RightBoundary` | `FixedTargetBoundary` |
| `RightRelative` | `FixedTargetFamily` |
| `rebase_from_relative_lifts` | `fixed_endpoint_lift_from_relative_lifts` |
| `transport_from_rebase` | `fixed_endpoint_transport_from_lift` |
| `transport_from_relative_fill` | `fixed_endpoint_transport_from_relative_fill` |

### fibrancy/boundary/retract_total.ny → fibrancy/boundary/hereditary_retract.ny

| Original | Current |
| --- | --- |
| `total_retract` | `hereditary_retract` |

### fibrancy/boundary/section_lifts.ny

| Original | Current |
| --- | --- |
| `LeftAt` | `LeftLiftAt` |
| `RightAt` | `RightLiftAt` |

### fibrancy/boundary/split_rebase.ny → fibrancy/boundary/split_lifts.ny

| Original | Current |
| --- | --- |
| `split_rebase_left` | `split_left_lift` |
| `split_rebase_right` | `split_right_lift` |

### fibrancy/boundary/total_assembly.ny → fibrancy/boundary/hereditary_assembly.ny

| Original | Current |
| --- | --- |
| `total_pi` | `hereditary_pi` |
| `total_pi_over` | `hereditary_pi_over` |
| `total_sigma` | `hereditary_sigma` |
| `total_sigma_over` | `hereditary_sigma_over` |

### fibrancy/boundary/total_presentation.ny → fibrancy/boundary/hereditary_presentation.ny

| Original | Current |
| --- | --- |
| `actual_presentation` | `compatible_section_presentation` |
| `presented_actual` | `presented_compatible_section` |
| `total_presented` | `hereditary_presented` |
| `total_presented_over` | `hereditary_presented_over` |

### fibrancy/boundary/twin_boundary.ny → fibrancy/boundary/fibrewise_self_product.ny

| Original | Current |
| --- | --- |
| `TwinFamily` | `FibrewiseSelfProduct` |
| `twin_apply_diagonal_n` | `fibrewise_apply_diagonal_n` |
| `twin_apply_first_n` | `fibrewise_apply_first_n` |
| `twin_apply_n` | `fibrewise_apply_n` |
| `twin_apply_projection_n` | `fibrewise_apply_projection_n` |
| `twin_apply_second_n` | `fibrewise_apply_second_n` |
| `twin_diagonal` | `fibrewise_diagonal` |
| `twin_first` | `fibrewise_first` |
| `twin_first_n` | `fibrewise_first_n` |
| `twin_pack_boundary` | `fibrewise_pack_boundary` |
| `twin_pack_n` | `fibrewise_pack_n` |
| `twin_second` | `fibrewise_second` |
| `twin_second_n` | `fibrewise_second_n` |

### fibrancy/boundary/uniform_local.ny → fibrancy/boundary/hereditary_inhabitance.ny

| Original | Current |
| --- | --- |
| `Total` | `Hereditary` |
| `actual_bridge_eqv` | `compatible_section_bridge_eqv` |
| `pack_actual` | `pack_compatible_section` |
| `selected_actual` | `selected_compatible_section` |
| `square_actual` | `square_compatible_section` |
| `total_actual` | `hereditary_compatible_section` |
| `total_actual_bridge` | `hereditary_compatible_section_bridge` |
| `total_actual_bridge_by_rel` | `hereditary_compatible_section_bridge_by_rel` |
| `total_actual_over` | `hereditary_compatible_section_over` |
| `unpack_actual` | `unpack_compatible_section` |

### fibrancy/boundary/uniform_selection.ny

| Original | Current |
| --- | --- |
| `CellN` | `CellAt` |
| `packed_total` | `packed_hereditary` |
| `total_contr` | `hereditary_from_contr` |

### fibrancy/boundary/weak_local.ny → fibrancy/boundary/weak_compatible_sections.ny

| Original | Current |
| --- | --- |
| `WeakActual` | `WeakCompatibleSection` |
| `WeakSpec` | `WeakSectionSpec` |
| `choose_actual` | `choose_compatible_section` |
| `total_weak` | `hereditary_weak_compatible_section` |
| `total_weak_over` | `hereditary_weak_compatible_section_over` |

### fibrancy/comparison/abstract_back_alignment.ny → fibrancy/comparison/abstract_backward_alignment.ny

| Original | Current |
| --- | --- |
| `AbstractBackCodeAt` | `AbstractBackwardCodeAt` |
| `AbstractBackFirstAt` | `AbstractBackwardFirstAt` |
| `AbstractBackFirstFill` | `AbstractBackwardFirstFill` |
| `AbstractBackFirstRequest` | `AbstractBackwardGivenFirst` |
| `AbstractBackFixedValue` | `AbstractBackwardFixedValue` |
| `abstract_back_a_child_map` | `abstract_backward_a_child_map` |
| `abstract_back_align_first` | `abstract_backward_align_first` |
| `abstract_back_aligned_first_path` | `abstract_backward_aligned_first_path` |
| `abstract_back_child_factor` | `abstract_backward_child_factor` |
| `abstract_back_child_factor_n` | `abstract_backward_child_factor_n` |
| `abstract_back_dep_split` | `abstract_backward_dep_split` |
| `abstract_back_first_map` | `abstract_backward_first_map` |
| `abstract_back_first_state` | `abstract_backward_first_state` |
| `abstract_back_first_value` | `abstract_backward_first_value` |
| `abstract_back_fixed_first` | `abstract_backward_fixed_first` |
| `abstract_back_fixed_first_path` | `abstract_backward_fixed_first_path` |
| `abstract_back_fresh_request` | `abstract_backward_fresh_given_first` |
| `abstract_back_grid_choice_a` | `abstract_backward_grid_choice_a` |
| `abstract_back_grid_required_law` | `abstract_backward_grid_required_law` |
| `abstract_back_pack` | `abstract_backward_pack` |
| `abstract_back_pack_first` | `abstract_backward_pack_first` |
| `abstract_back_param_a` | `abstract_backward_param_a` |
| `abstract_back_param_a_law` | `abstract_backward_param_a_law` |
| `abstract_back_required_child` | `abstract_backward_required_child` |
| `abstract_back_required_first` | `abstract_backward_required_first` |
| `abstract_back_required_first_path` | `abstract_backward_required_first_path` |
| `abstract_back_unalign_first` | `abstract_backward_unalign_first` |
| `abstract_back_unalign_round` | `abstract_backward_unalign_round` |

### fibrancy/comparison/abstract_back_bridge.ny → fibrancy/comparison/abstract_backward_bridge.ny

| Original | Current |
| --- | --- |
| `AbstractBackBridgeBoundary` | `AbstractBackwardBridgeBoundary` |
| `AbstractBackBridgeCode` | `AbstractBackwardBridgeCode` |
| `AbstractBackBridgeFirst` | `AbstractBackwardBridgeFirst` |
| `AbstractBackBridgeLeft` | `AbstractBackwardBridgeLeft` |
| `AbstractBackBridgeRight` | `AbstractBackwardBridgeRight` |
| `abstract_back_bridge_cell` | `abstract_backward_bridge_cell` |
| `abstract_back_bridge_child` | `abstract_backward_bridge_child` |
| `abstract_back_bridge_child_a` | `abstract_backward_bridge_child_a` |
| `abstract_back_bridge_child_b` | `abstract_backward_bridge_child_b` |
| `abstract_back_bridge_code` | `abstract_backward_bridge_code` |
| `abstract_back_bridge_code_at` | `abstract_backward_bridge_code_at` |
| `abstract_back_bridge_depth` | `abstract_backward_bridge_dimension` |
| `abstract_back_bridge_fill` | `abstract_backward_bridge_fill` |
| `abstract_back_bridge_first` | `abstract_backward_bridge_first` |
| `abstract_back_bridge_left` | `abstract_backward_bridge_left` |
| `abstract_back_bridge_previous` | `abstract_backward_bridge_previous` |
| `abstract_back_bridge_right` | `abstract_backward_bridge_right` |
| `abstract_back_bridge_seed` | `abstract_backward_bridge_seed` |

### fibrancy/comparison/abstract_back_cube.ny → fibrancy/comparison/abstract_backward_cube.ny

| Original | Current |
| --- | --- |
| `BackCubeBoundary` | `AbstractBackwardCubeBoundary` |
| `BackCubeCode` | `AbstractBackwardCubeCode` |
| `BackCubeFibre` | `AbstractBackwardCubeFibre` |
| `BackCubeLeft` | `AbstractBackwardCubeLeft` |
| `BackCubeRight` | `AbstractBackwardCubeRight` |
| `BackRelativeCode` | `AbstractBackwardCubeRelativeCode` |
| `BackSquareCode` | `AbstractBackwardCubeSquareCode` |
| `BackSquareFirst` | `AbstractBackwardCubeSquareFirst` |
| `back_abstract_cube_fill` | `abstract_backward_cube_fill` |
| `back_cube_direct_child` | `abstract_backward_cube_direct_child` |
| `back_cube_direct_child_a` | `abstract_backward_cube_direct_child_a` |
| `back_cube_direct_child_b` | `abstract_backward_cube_direct_child_b` |
| `back_cube_first_type` | `AbstractBackwardCubeFirst` |
| `back_cube_fresh_base` | `abstract_backward_cube_fresh_base` |
| `back_cube_left` | `abstract_backward_cube_left` |
| `back_cube_recursive_code` | `abstract_backward_cube_recursive_code` |
| `back_cube_recursive_code_at` | `abstract_backward_cube_recursive_code_at` |
| `back_cube_recursive_first` | `abstract_backward_cube_recursive_first` |
| `back_cube_right` | `abstract_backward_cube_right` |
| `back_cube_seed` | `abstract_backward_cube_seed` |
| `back_cube_swap12` | `abstract_backward_cube_swap12` |
| `back_cube_swap23` | `abstract_backward_cube_swap23` |
| `back_d2` | `cube_dimension_two` |
| `back_d3` | `cube_dimension_three` |

### fibrancy/comparison/abstract_back_family.ny → fibrancy/comparison/abstract_backward_family.ny

| Original | Current |
| --- | --- |
| `AbstractBackA` | `AbstractBackwardA` |
| `AbstractBackB` | `AbstractBackwardB` |
| `AbstractBackChoice` | `AbstractBackwardChoice` |
| `AbstractBackComplete` | `AbstractBackwardComplete` |
| `AbstractBackPick` | `AbstractBackwardPick` |
| `abstract_back_child_code_at` | `abstract_backward_child_code_at` |
| `abstract_back_child_map` | `abstract_backward_child_map` |
| `abstract_back_child_state` | `abstract_backward_child_state` |
| `abstract_back_choice` | `abstract_backward_choice` |
| `abstract_back_inverse` | `abstract_backward_inverse` |
| `abstract_back_left` | `abstract_backward_left` |
| `abstract_back_pick_contr` | `abstract_backward_pick_contr` |
| `abstract_back_required` | `abstract_backward_required` |
| `abstract_back_right` | `abstract_backward_right` |
| `abstract_back_selected` | `abstract_backward_selected` |

### fibrancy/comparison/abstract_back_grid.ny → fibrancy/comparison/abstract_backward_grid.ny

| Original | Current |
| --- | --- |
| `AbstractBackGridA` | `AbstractBackwardGridA` |
| `AbstractBackGridB` | `AbstractBackwardGridB` |
| `AbstractBackGridBase` | `AbstractBackwardGridBase` |
| `AbstractBackGridPick` | `AbstractBackwardGridPick` |
| `abstract_back_grid_child` | `abstract_backward_grid_child` |
| `abstract_back_grid_choice` | `abstract_backward_grid_choice` |
| `abstract_back_grid_inverse` | `abstract_backward_grid_inverse` |
| `abstract_back_grid_path` | `abstract_backward_grid_path` |
| `abstract_back_grid_required` | `abstract_backward_grid_required` |
| `abstract_back_grid_selected` | `abstract_backward_grid_selected` |

### fibrancy/comparison/abstract_back_square.ny → fibrancy/comparison/abstract_backward_square.ny

| Original | Current |
| --- | --- |
| `AbstractBackSquareBoundary` | `AbstractBackwardSquareBoundary` |
| `AbstractBackSquareCode` | `AbstractBackwardSquareCode` |
| `AbstractBackSquareFirst` | `AbstractBackwardSquareFirst` |
| `AbstractBackSquareLeft` | `AbstractBackwardSquareLeft` |
| `AbstractBackSquareRight` | `AbstractBackwardSquareRight` |
| `abstract_back_square_cell` | `abstract_backward_square_cell` |
| `abstract_back_square_child` | `abstract_backward_square_child` |
| `abstract_back_square_child_a` | `abstract_backward_square_child_a` |
| `abstract_back_square_child_b` | `abstract_backward_square_child_b` |
| `abstract_back_square_code` | `abstract_backward_square_code` |
| `abstract_back_square_code_at` | `abstract_backward_square_code_at` |
| `abstract_back_square_depth` | `abstract_backward_square_dimension` |
| `abstract_back_square_fill` | `abstract_backward_square_fill` |
| `abstract_back_square_first` | `abstract_backward_square_first` |
| `abstract_back_square_left` | `abstract_backward_square_left` |
| `abstract_back_square_previous` | `abstract_backward_square_previous` |
| `abstract_back_square_right` | `abstract_backward_square_right` |
| `abstract_back_square_seed` | `abstract_backward_square_seed` |
| `abstract_back_square_swap` | `abstract_backward_square_swap` |

### fibrancy/comparison/abstract_back_transfer.ny → fibrancy/comparison/abstract_backward_transfer.ny

| Original | Current |
| --- | --- |
| `back_compare_with` | `backward_comparison_with_bridge_equiv` |
| `back_compare_with_at` | `backward_comparison_with_bridge_equiv_at` |
| `back_transfer_with` | `backward_transfer_with_bridge_equiv` |
| `next_at_with` | `bridge_equiv_at_with` |

### fibrancy/comparison/abstract_backward_alignment.ny

| Original | Current |
| --- | --- |
| `AbstractBackwardPrescribedFirst` | `AbstractBackwardGivenFirst` |
| `abstract_backward_actual_child` | `abstract_backward_given_child` |
| `abstract_backward_actual_child_path` | `abstract_backward_given_child_path` |
| `abstract_backward_fresh_prescribed_first` | `abstract_backward_fresh_given_first` |

### fibrancy/comparison/abstract_backward_cube.ny

| Original | Current |
| --- | --- |
| `BackwardCubeBoundary` | `AbstractBackwardCubeBoundary` |
| `BackwardCubeCode` | `AbstractBackwardCubeCode` |
| `BackwardCubeFibre` | `AbstractBackwardCubeFibre` |
| `BackwardCubeLeft` | `AbstractBackwardCubeLeft` |
| `BackwardCubeRight` | `AbstractBackwardCubeRight` |
| `BackwardRelativeCode` | `AbstractBackwardCubeRelativeCode` |
| `BackwardSquareCode` | `AbstractBackwardCubeSquareCode` |
| `BackwardSquareFirst` | `AbstractBackwardCubeSquareFirst` |
| `backward_abstract_cube_fill` | `abstract_backward_cube_fill` |
| `backward_cube_direct_child` | `abstract_backward_cube_direct_child` |
| `backward_cube_direct_child_a` | `abstract_backward_cube_direct_child_a` |
| `backward_cube_direct_child_b` | `abstract_backward_cube_direct_child_b` |
| `backward_cube_first_type` | `AbstractBackwardCubeFirst` |
| `backward_cube_fresh_base` | `abstract_backward_cube_fresh_base` |
| `backward_cube_left` | `abstract_backward_cube_left` |
| `backward_cube_recursive_code` | `abstract_backward_cube_recursive_code` |
| `backward_cube_recursive_code_at` | `abstract_backward_cube_recursive_code_at` |
| `backward_cube_recursive_first` | `abstract_backward_cube_recursive_first` |
| `backward_cube_right` | `abstract_backward_cube_right` |
| `backward_cube_seed` | `abstract_backward_cube_seed` |
| `backward_cube_swap12` | `abstract_backward_cube_swap12` |
| `backward_cube_swap23` | `abstract_backward_cube_swap23` |
| `backward_d2` | `cube_dimension_two` |
| `backward_d3` | `cube_dimension_three` |

### fibrancy/comparison/abstract_backward_fill.ny

| Original | Current |
| --- | --- |
| `abstract_back_fill1` | `abstract_backward_fill1` |
| `abstract_back_fill2` | `abstract_backward_fill2` |
| `abstract_back_fill3` | `abstract_backward_fill3` |

### fibrancy/comparison/abstract_backward_transfer.ny

| Original | Current |
| --- | --- |
| `backward_comparison_with` | `backward_comparison_with_bridge_equiv` |
| `backward_comparison_with_at` | `backward_comparison_with_bridge_equiv_at` |
| `backward_transfer_with` | `backward_transfer_with_bridge_equiv` |

### fibrancy/comparison/abstract_bridge.ny → fibrancy/comparison/abstract_forward_bridge.ny

| Original | Current |
| --- | --- |
| `AbstractBridgeBoundary` | `AbstractForwardBridgeBoundary` |
| `AbstractBridgeCode` | `AbstractForwardBridgeCode` |
| `AbstractBridgeFirst` | `AbstractForwardBridgeFirst` |
| `AbstractBridgeLeft` | `AbstractForwardBridgeLeft` |
| `AbstractBridgeRight` | `AbstractForwardBridgeRight` |
| `abstract_bridge_cell` | `abstract_forward_bridge_cell` |
| `abstract_bridge_child` | `abstract_forward_bridge_child` |
| `abstract_bridge_code` | `abstract_forward_bridge_code` |
| `abstract_bridge_depth` | `abstract_forward_bridge_dimension` |
| `abstract_bridge_dimension` | `abstract_forward_bridge_dimension` |
| `abstract_bridge_fill` | `abstract_forward_bridge_fill` |
| `abstract_bridge_first` | `abstract_forward_bridge_first` |
| `abstract_bridge_left` | `abstract_forward_bridge_left` |
| `abstract_bridge_previous` | `abstract_forward_bridge_previous` |
| `abstract_bridge_right` | `abstract_forward_bridge_right` |
| `abstract_bridge_seed` | `abstract_forward_bridge_seed` |

### fibrancy/comparison/abstract_cube.ny → fibrancy/comparison/abstract_forward_cube.ny

| Original | Current |
| --- | --- |
| `CubeBoundary` | `AbstractForwardCubeBoundary` |
| `CubeCode` | `AbstractForwardCubeCode` |
| `CubeFibre` | `AbstractForwardCubeFibre` |
| `CubeLeft` | `AbstractForwardCubeLeft` |
| `CubeRight` | `AbstractForwardCubeRight` |
| `RelativeCode` | `AbstractForwardCubeRelativeCode` |
| `SquareCode` | `AbstractForwardCubeSquareCode` |
| `SquareFirst` | `AbstractForwardCubeSquareFirst` |
| `abstract_cube_fill` | `abstract_forward_cube_fill` |
| `cube_direct_child` | `abstract_forward_cube_direct_child` |
| `cube_first_type` | `AbstractForwardCubeFirst` |
| `cube_fresh_base` | `abstract_forward_cube_fresh_base` |
| `cube_left` | `abstract_forward_cube_left` |
| `cube_recursive_code` | `abstract_forward_cube_recursive_code` |
| `cube_recursive_first` | `abstract_forward_cube_recursive_first` |
| `cube_right` | `abstract_forward_cube_right` |
| `cube_seed` | `abstract_forward_cube_seed` |
| `cube_swap12` | `abstract_forward_cube_swap12` |
| `cube_swap23` | `abstract_forward_cube_swap23` |
| `d2` | `cube_dimension_two` |
| `d3` | `cube_dimension_three` |

### fibrancy/comparison/abstract_forward_family.ny

| Original | Current |
| --- | --- |
| `AbstractFreshInput` | `AbstractForwardFreshInput` |
| `abstract_cell_left` | `abstract_forward_cell_left` |
| `abstract_cell_right` | `abstract_forward_cell_right` |
| `abstract_child_map` | `abstract_forward_child_map` |

### fibrancy/comparison/abstract_forward_fill.ny

| Original | Current |
| --- | --- |
| `abstract_fill1` | `abstract_forward_fill1` |
| `abstract_fill2` | `abstract_forward_fill2` |
| `abstract_fill3` | `abstract_forward_fill3` |

### fibrancy/comparison/abstract_next_transfer.ny → fibrancy/comparison/abstract_forward_transfer.ny

| Original | Current |
| --- | --- |
| `transfer_compare_with_next` | `forward_comparison_with_bridge_equiv` |
| `transfer_with_next` | `forward_transfer_with_bridge_equiv` |

### fibrancy/comparison/abstract_present_seeds.ny → fibrancy/comparison/abstract_existing_seeds.ny

| Original | Current |
| --- | --- |
| `AbstractPresentData` | `AbstractExistingData` |
| `abstract_backward_present` | `abstract_backward_existing` |
| `abstract_forward_present` | `abstract_forward_existing` |
| `abstract_forward_present_bridge_child` | `abstract_forward_existing_bridge_child` |
| `abstract_forward_present_bridge_right` | `abstract_forward_existing_bridge_right` |
| `abstract_present_seed` | `abstract_existing_seed` |

### fibrancy/comparison/abstract_square.ny → fibrancy/comparison/abstract_forward_square.ny

| Original | Current |
| --- | --- |
| `AbstractSquareBoundary` | `AbstractForwardSquareBoundary` |
| `AbstractSquareCode` | `AbstractForwardSquareCode` |
| `AbstractSquareFirst` | `AbstractForwardSquareFirst` |
| `AbstractSquareLeft` | `AbstractForwardSquareLeft` |
| `AbstractSquareRight` | `AbstractForwardSquareRight` |
| `abstract_square_cell` | `abstract_forward_square_cell` |
| `abstract_square_child` | `abstract_forward_square_child` |
| `abstract_square_code` | `abstract_forward_square_code` |
| `abstract_square_depth` | `abstract_forward_square_dimension` |
| `abstract_square_dimension` | `abstract_forward_square_dimension` |
| `abstract_square_fill` | `abstract_forward_square_fill` |
| `abstract_square_first` | `abstract_forward_square_first` |
| `abstract_square_left` | `abstract_forward_square_left` |
| `abstract_square_previous` | `abstract_forward_square_previous` |
| `abstract_square_right` | `abstract_forward_square_right` |
| `abstract_square_seed` | `abstract_forward_square_seed` |
| `abstract_square_swap` | `abstract_forward_square_swap` |

### fibrancy/comparison/back_transfer.ny → fibrancy/comparison/backward_transfer.ny

| Original | Current |
| --- | --- |
| `FibLifts` | `ComparisonLifts` |
| `back_compare` | `backward_comparison` |
| `back_compare_at` | `backward_comparison_at` |
| `back_transfer` | `backward_transfer` |
| `fib_lifts` | `comparison_lifts` |
| `next_at` | `bridge_equiv_at` |

### fibrancy/comparison/backward_step.ny → fibrancy/comparison/backward.ny

| Original | Current |
| --- | --- |
| `BackAInput` | `BackwardAInput` |
| `BackBInput` | `BackwardBInput` |
| `BackChildCode` | `BackwardChildComparison` |
| `BackChildObs` | `BackwardChildObs` |
| `BackChildSection` | `BackwardChildSection` |
| `BackEta` | `BackwardObservationEta` |
| `BackFibre` | `BackwardFibre` |
| `BackRelative` | `BackwardBoundaryFibre` |
| `BackRelativeState` | `BackwardBoundary` |
| `BackState` | `BackwardState` |
| `BackStep` | `BackwardObservations` |
| `BackStepCode` | `BackwardObservationProduct` |
| `back_canonical` | `fill_backward_boundary` |
| `back_child` | `backward_child` |
| `back_child_spec` | `backward_child_spec` |
| `back_input_eqv` | `backward_input_eqv` |
| `back_left` | `backward_left` |
| `back_right` | `backward_right` |
| `back_round` | `backward_observations_assemble` |
| `back_step_code_eqv` | `backward_observation_product_eqv` |
| `child` (field) | `children` |
| `decode_back` | `assemble_backward_observations` |
| `decode_back_fst` | `assemble_backward_observations_fst` |
| `decode_back_snd` | `assemble_backward_observations_snd` |
| `encode_back` | `backward_observations` |
| `fib_bisim_assuming_eta` | `comparison_bisim_from_observation_eta` |
| `fib_total11_assuming_eta` | `comparison_hereditary11_from_observation_eta` |
| `ll` (field) | `left` |
| `lr` (field) | `right` |
| `total_back_relative` | `hereditary_backward_fibre` |
| `total_back_step` | `hereditary_backward_observations` |
| `total_back_step_from_relative` | `hereditary_backward_observations_from_fibre` |
| `total_backward_assuming_eta` | `hereditary_backward_from_observation_eta` |
| `total_child_section` | `hereditary_backward_child_section` |

### fibrancy/comparison/backward_step_fibrant.ny → fibrancy/comparison/backward_observation_fibrant.ny

| Original | Current |
| --- | --- |
| `BackStepPackageAt` | `BackwardObservationPackageAt` |
| `BackStepRep` | `BackwardObservationRep` |
| `back_package_left` | `backward_package_left` |
| `back_package_right` | `backward_package_right` |
| `back_step_rep_n` | `backward_observation_rep_n` |
| `backward_step_fibrant_lifts` | `backward_observation_fibrant_lifts` |

### fibrancy/comparison/backward_step_rebase.ny → fibrancy/comparison/backward_observation_fixed_lifts.ny

| Original | Current |
| --- | --- |
| `back_rebase_package_left` | `backward_package_left_from_fixed` |
| `back_rebase_package_right` | `backward_package_right_from_fixed` |
| `backward_step_rebase_lifts` | `backward_observation_lifts_from_fixed` |

### fibrancy/comparison/calibration_tower.ny → fibrancy/comparison/identity_comparison_tower.ny

| Original | Current |
| --- | --- |
| `IdentityFamily` | `IdentityComparisonFamily` |
| `IdentityFibre` | `IdentityComparisonFibre` |
| `NormalizationFamily` | `SelfComparisonCoherenceFamily` |
| `NormalizationFibre` | `SelfComparisonCoherenceFibre` |
| `backward_calibration` | `backward_identity_comparison` |
| `backward_calibration_aligned` | `backward_identity_comparison_aligned` |
| `backward_calibration_base_path` | `backward_identity_comparison_base_path` |
| `backward_calibration_diagonal_n` | `backward_identity_comparison_diagonal_n` |
| `backward_calibration_first_n` | `backward_identity_comparison_first_n` |
| `backward_calibration_n` | `backward_identity_comparison_n` |
| `backward_calibration_second_n` | `backward_identity_comparison_second_n` |
| `backward_normalization` | `backward_self_comparison_coherence` |
| `calibration_first` | `identity_comparison_source` |
| `calibration_second` | `identity_comparison_target` |
| `forward_calibration` | `forward_identity_comparison` |
| `forward_calibration_aligned` | `forward_identity_comparison_aligned` |
| `forward_calibration_base_path` | `forward_identity_comparison_base_path` |
| `forward_calibration_diagonal_n` | `forward_identity_comparison_diagonal_n` |
| `forward_calibration_first_n` | `forward_identity_comparison_first_n` |
| `forward_calibration_n` | `forward_identity_comparison_n` |
| `forward_calibration_second_n` | `forward_identity_comparison_second_n` |
| `forward_normalization` | `forward_self_comparison_coherence` |
| `normalization_identity` | `self_comparison_coherence_refl` |
| `normalization_raw` | `self_comparison_coherence_raw` |

### fibrancy/comparison/code_boundary_rebase.ny → fibrancy/comparison/comparison_endpoint_replacement.ny

| Original | Current |
| --- | --- |
| `code_obs_bridge` | `comparison_bridge_from_obs_eq` |
| `rebase_code_pair` | `replace_bridge_endpoints` |
| `replace_code_bridge` | `replace_comparison_endpoints` |

### fibrancy/comparison/code_observations.ny → fibrancy/comparison/comparison_observations.ny

| Original | Current |
| --- | --- |
| `Code` | `Comparison` |
| `CodeObsEq` | `ComparisonObsEq` |
| `CodeState` | `ComparisonState` |
| `LeftCode` | `ComparisonLeftObs` |
| `RightCode` | `ComparisonRightObs` |
| `code_child_state` | `comparison_child_state` |
| `code_obs_cat` | `comparison_obs_cat` |
| `code_obs_inv` | `comparison_obs_inv` |
| `code_obs_refl` | `comparison_obs_refl` |
| `left_code` | `comparison_left_obs` |
| `right_code` | `comparison_right_obs` |

### fibrancy/comparison/comparison_rebase.ny → fibrancy/comparison/comparison_composition.ny

| Original | Current |
| --- | --- |
| `fib_id_compose` | `identity_comparison_compose` |
| `fib_id_inverse` | `identity_comparison_inverse` |
| `fib_postcompose` | `comparison_postcompose` |
| `fib_precompose` | `comparison_precompose` |

### fibrancy/comparison/comparison_requests.ny → fibrancy/comparison/given_comparisons.ny

| Original | Current |
| --- | --- |
| `BackCompareFill` | `BackwardCompareFill` |
| `BackPathCompare` | `BackwardPathCompare` |
| `BackPathFill` | `BackwardPathFill` |
| `BackSplitFill` | `BackwardSplitFill` |
| `back_compare_path_section` | `backward_compare_path_section` |
| `back_fresh_code` | `backward_fresh_code` |
| `back_request_code` | `backward_given_code` |

### fibrancy/comparison/comparison_steps_uniform.ny → fibrancy/comparison/observation_families.ny

| Original | Current |
| --- | --- |
| `ActualFamily` | `CompatibleSectionFamily` |
| `BackwardStepFamily` | `BackwardObservationFamily` |
| `ForwardStepFamily` | `ForwardObservationFamily` |
| `StepPackage` | `ObservationPackage` |
| `actual_fill_n` | `compatible_section_fill_n` |
| `backward_step_base` | `backward_observation_base` |
| `backward_step_fill_n` | `backward_observation_fill_n` |
| `backward_step_relative` | `backward_boundary_of_base` |
| `backward_step_rep` | `backward_observation_rep` |
| `forward_step_base` | `forward_observation_base` |
| `forward_step_fill_n` | `forward_observation_fill_n` |
| `forward_step_relative` | `forward_boundary_of_base` |
| `forward_step_rep` | `forward_observation_rep` |

### fibrancy/comparison/comparison_tower.ny

| Original | Current |
| --- | --- |
| `FibBisimulation` | `ComparisonBisimulation` |
| `backward_total_from_fillers` | `backward_hereditary_from_fillers` |
| `fib_bisim_from_fillers` | `comparison_bisim_from_fillers` |
| `fib_total_from_fillers` | `comparison_hereditary11_from_fillers` |
| `fillers_from_fib_bisim` | `fillers_from_comparison_bisim` |
| `forward_total_from_fillers` | `forward_hereditary_from_fillers` |

### fibrancy/comparison/cube_recursive_first.ny

| Original | Current |
| --- | --- |
| `CubeBoundary` | `ForwardCubeBoundary` |
| `CubeLeft` | `ForwardCubeLeft` |
| `CubeRight` | `ForwardCubeRight` |
| `SquareFirst` | `ForwardSquareFirst` |
| `cube_direct_child` | `forward_cube_direct_child` |
| `cube_first_type` | `ForwardCubeFirst` |
| `cube_fresh_base` | `forward_cube_fresh_base` |
| `cube_left` | `forward_cube_left` |
| `cube_recursive_first` | `forward_cube_recursive_first` |
| `cube_right` | `forward_cube_right` |
| `cube_seed` | `forward_cube_seed` |
| `cube_swap12` | `forward_cube_swap12` |
| `cube_swap23` | `forward_cube_swap23` |
| `d2` | `cube_dimension_two` |
| `d3` | `cube_dimension_three` |

### fibrancy/comparison/cube_seed_assembly.ny

| Original | Current |
| --- | --- |
| `cube_depth_three` | `cube_dimension_three` |
| `cube_depth_two` | `cube_dimension_two` |

### fibrancy/comparison/endpoint_pack_comparison.ny

| Original | Current |
| --- | --- |
| `backward_packed_step_n` | `backward_packed_observations_n` |
| `backward_prescribed_replace` | `backward_given_replace` |
| `backward_request_replace` | `backward_given_replace` |
| `forward_packed_step_n` | `forward_packed_observations_n` |
| `forward_prescribed_replace` | `forward_given_replace` |
| `forward_request_replace` | `forward_given_replace` |

### fibrancy/comparison/endpoint_patch.ny → fibrancy/comparison/endpoint_replacement.ny

| Original | Current |
| --- | --- |
| `backward_replace_code` | `backward_replace_comparison` |
| `backward_replace_step` | `backward_replace_observations_law` |
| `backward_step_retarget` | `backward_replace_observations` |
| `forward_replace_code` | `forward_replace_comparison` |
| `forward_replace_step` | `forward_replace_observations_law` |
| `forward_step_retarget` | `forward_replace_observations` |

### fibrancy/comparison/endpoint_patch_tower.ny → fibrancy/comparison/endpoint_replacement_tower.ny

| Original | Current |
| --- | --- |
| `BackwardEndpointPatchFamily` | `BackwardEndpointReplacementFamily` |
| `BackwardEndpointPatchState` | `BackwardEndpointReplacementState` |
| `ForwardEndpointPatchFamily` | `ForwardEndpointReplacementFamily` |
| `ForwardEndpointPatchState` | `ForwardEndpointReplacementState` |
| `backward_endpoint_patch_n` | `backward_endpoint_replacement_n` |
| `backward_endpoint_step_law` | `backward_endpoint_observations_law` |
| `backward_endpoint_step_n` | `backward_endpoint_observations_n` |
| `backward_longitudinal` | `backward_observation_package_map` |
| `forward_endpoint_patch_n` | `forward_endpoint_replacement_n` |
| `forward_endpoint_step_law` | `forward_endpoint_observations_law` |
| `forward_endpoint_step_n` | `forward_endpoint_observations_n` |
| `forward_longitudinal` | `forward_observation_package_map` |

### fibrancy/comparison/eta_assembly.ny

| Original | Current |
| --- | --- |
| `FibreEta` | `ForwardObservationEta` |
| `total_forward_assuming_eta` | `hereditary_forward_from_observation_eta` |
| `total_relative_from_children` | `hereditary_forward_fibre_from_children` |
| `total_relative_from_step` | `hereditary_forward_fibre_from_observations` |
| `total_step_from_relative` | `hereditary_forward_observations_from_fibre` |

### fibrancy/comparison/fibrancy_bridge_patch.ny → fibrancy/comparison/fibrancy_endpoint_replacement.ny

| Original | Current |
| --- | --- |
| `patch_fibrancy` | `replace_fibrancy_endpoints` |
| `patch_fibrancy_back` | `replace_fibrancy_endpoints_reversed` |
| `patch_fibrancy_back_code` | `replace_fibrancy_endpoints_reversed_code` |
| `patch_fibrancy_code` | `replace_fibrancy_endpoints_code` |
| `patch_pair` | `replace_pair_endpoints` |
| `patch_pair_back` | `replace_pair_endpoints_reversed` |
| `patch_pair_back_code` | `replace_pair_endpoints_reversed_code` |
| `patch_pair_back_code_at` | `replace_pair_endpoints_reversed_code_at` |
| `patch_pair_code` | `replace_pair_endpoints_code` |
| `patch_pair_code_at` | `replace_pair_endpoints_code_at` |

### fibrancy/comparison/fibre_step.ny → fibrancy/comparison/forward.ny

| Original | Current |
| --- | --- |
| `ChildFamily` | `ForwardChildFamily` |
| `ChildInput` | `ForwardChildInput` |
| `RelativeFibre` | `ForwardBoundaryFibre` |
| `RelativeState` | `ForwardBoundary` |
| `Step` | `ForwardObservations` |
| `StepCode` | `ForwardObservationProduct` |
| `actual_left` | `bridge_left_section` |
| `actual_right` | `bridge_right_section` |
| `canonical` | `fill_forward_boundary` |
| `child_at` | `forward_child_at` |
| `child_state` | `forward_child_state` |
| `decode_fst` | `assemble_forward_observations_fst` |
| `decode_snd` | `assemble_forward_observations_snd` |
| `decode_step` | `assemble_forward_observations` |
| `encode_step` | `forward_observations` |
| `li` (field) | `children` |
| `ll` (field) | `left` |
| `long_child` | `forward_child` |
| `long_left` | `forward_left` |
| `long_right` | `forward_right` |
| `lr` (field) | `right` |
| `spec_left` | `bridge_left_spec` |
| `spec_right` | `bridge_right_spec` |
| `step_code_eqv` | `forward_observation_product_eqv` |
| `step_round` | `forward_observations_assemble` |
| `total_step` | `hereditary_forward_observations` |

### fibrancy/comparison/forward_step_fibrant.ny → fibrancy/comparison/forward_observation_fibrant.ny

| Original | Current |
| --- | --- |
| `forward_step_fibrant_lifts` | `forward_observation_fibrant_lifts` |
| `forward_step_fibrant_n` | `forward_observation_fibrant_n` |

### fibrancy/comparison/forward_step_lifts.ny → fibrancy/comparison/forward_observation_lifts.ny

| Original | Current |
| --- | --- |
| `ForwardStepPackageAt` | `ForwardObservationPackageAt` |
| `actual_lifts_n` | `compatible_section_lifts_n` |
| `forward_step_input` | `ForwardObservationInput` |
| `forward_step_left_n` | `forward_observation_left_n` |
| `forward_step_lift_rep` | `forward_observation_lift_rep` |
| `forward_step_right_n` | `forward_observation_right_n` |

### fibrancy/comparison/forward_step_rebase.ny → fibrancy/comparison/forward_observation_fixed_lifts.ny

| Original | Current |
| --- | --- |
| `forward_step_left_rebase` | `forward_observation_left_from_fixed` |
| `forward_step_rebase_lifts` | `forward_observation_lifts_from_fixed` |
| `forward_step_right_rebase` | `forward_observation_right_from_fixed` |

### fibrancy/comparison/fresh_child_endpoints.ny

| Original | Current |
| --- | --- |
| `back_endpoint_a` | `backward_endpoint_a` |
| `back_endpoint_b` | `backward_endpoint_b` |
| `back_endpoint_code` | `backward_endpoint_code` |
| `back_endpoint_inverse` | `backward_endpoint_inverse` |
| `back_endpoint_inverse_law` | `backward_endpoint_inverse_law` |
| `back_endpoint_request` | `backward_given_endpoint` |
| `backward_prescribed_endpoint` | `backward_given_endpoint` |

### fibrancy/comparison/fresh_child_uniform.ny

| Original | Current |
| --- | --- |
| `back_cell_spec` | `backward_cell_spec` |

### fibrancy/comparison/fresh_first_factor.ny

| Original | Current |
| --- | --- |
| `BackFirstAt` | `BackwardFirstAt` |
| `BackFirstFill` | `BackwardFirstFill` |
| `BackFirstRequest` | `BackwardGivenFirst` |
| `BackFixedValue` | `BackwardFixedValue` |
| `BackwardPrescribedFirst` | `BackwardGivenFirst` |
| `back_a_child_map` | `backward_a_child_map` |
| `back_align_first` | `backward_align_first` |
| `back_aligned_first_path` | `backward_aligned_first_path` |
| `back_child_factor` | `backward_child_factor` |
| `back_child_factor_n` | `backward_child_factor_n` |
| `back_direct_child` | `backward_direct_child` |
| `back_first_state` | `backward_first_state` |
| `back_first_value` | `backward_first_value` |
| `back_fixed_first` | `backward_fixed_first` |
| `back_fixed_first_path` | `backward_fixed_first_path` |
| `back_fresh_request` | `backward_fresh_given_first` |
| `back_required_child` | `backward_required_child` |
| `back_required_first` | `backward_required_first` |
| `back_required_first_path` | `backward_required_first_path` |
| `back_unalign_first` | `backward_unalign_first` |
| `back_unalign_round` | `backward_unalign_round` |
| `backward_fresh_prescribed_first` | `backward_fresh_given_first` |

### fibrancy/comparison/fresh_reverse_alignment.ny → fibrancy/comparison/fresh_backward_alignment.ny

| Original | Current |
| --- | --- |
| `BackAParam` | `BackwardAParam` |
| `BackBParam` | `BackwardBParam` |
| `BackComplete` | `BackwardComplete` |
| `BackFreshA` | `BackwardFreshA` |
| `BackFreshB` | `BackwardFreshB` |
| `BackFreshBase` | `BackwardFreshBase` |
| `BackFreshPick` | `BackwardFreshPick` |
| `BackParamPick` | `BackwardParamPick` |
| `back_fresh_child_path` | `backward_fresh_child_path` |
| `back_fresh_choice` | `backward_fresh_choice` |
| `back_fresh_choice_a` | `backward_fresh_choice_a` |
| `back_fresh_inverse` | `backward_fresh_inverse` |
| `back_fresh_pick_contr` | `backward_fresh_pick_contr` |
| `back_fresh_pick_path` | `backward_fresh_pick_path` |
| `back_fresh_required` | `backward_fresh_required` |
| `back_fresh_required_grid_law` | `backward_fresh_required_grid_law` |
| `back_fresh_selected` | `backward_fresh_selected` |
| `back_fresh_selected_child` | `backward_fresh_selected_child` |
| `back_fresh_selected_grid_law` | `backward_fresh_selected_grid_law` |
| `back_param_a` | `backward_param_a` |
| `back_param_a_law` | `backward_param_a_law` |
| `back_param_choice` | `backward_param_choice` |
| `back_param_contr` | `backward_param_contr` |
| `back_param_inverse` | `backward_param_inverse` |
| `back_param_required` | `backward_param_required` |
| `back_param_selected` | `backward_param_selected` |

### fibrancy/comparison/guarded_clause_machine.ny

| Original | Current |
| --- | --- |
| `clause_generate` (constructor) | `machine_canonical` |
| `clause_reuse` (constructor) | `machine_witness` |
| `machine_generate_child_law` | `machine_canonical_child_law` |
| `machine_reuse_child_law` | `machine_witness_child_law` |

### fibrancy/comparison/guarded_present_crossings.ny → fibrancy/comparison/guarded_existing_crossings.ny

| Original | Current |
| --- | --- |
| `marked_cell_high_actual` | `marked_cell_high_witness` |
| `marked_cell_low_actual` | `marked_cell_low_witness` |
| `present_clause_high_crossing` | `existing_clause_high_crossing` |
| `present_clause_low_crossing` | `existing_clause_low_crossing` |
| `present_outer_identity` | `existing_outer_identity` |

### fibrancy/comparison/higher.ny → fibrancy/comparison/canonical_boundaries.ny

| Original | Current |
| --- | --- |
| `backward_centre` | `backward_pair_centre` |
| `forward_centre` | `forward_pair_centre` |

### fibrancy/comparison/identity_comparison.ny

| Original | Current |
| --- | --- |
| `fib_common_source` | `comparison_common_source` |
| `fib_common_target` | `comparison_common_target` |
| `fib_id_compare` | `comparison_refl` |
| `next_id_law` | `bridge_equiv_id_law` |

### fibrancy/comparison/indexed_observation_clauses.ny

| Original | Current |
| --- | --- |
| `ClauseAxis` | `ExistingAxis` |
| `ClauseMark` | `MarkedAxis` |
| `actual_clause_table` | `witness_clause_table` |
| `clause_actual_cell` | `clause_witness_cell` |
| `clause_axis_number` | `existing_axis_number` |
| `clause_child_actual` | `clause_child_witness` |
| `clause_fresh` (constructor) | `axis_fresh` |
| `clause_inner` (constructor) | `axis_inner` |
| `clause_outer` (constructor) | `axis_outer` |
| `clause_present` (constructor) | `axis_existing` |
| `clause_present_child` | `clause_existing_child` |
| `clause_residual` | `remaining_dimension` |

### fibrancy/comparison/inner_criterion.ny

| Original | Current |
| --- | --- |
| `FibFibreFibrancy` | `ComparisonFibreFibrancy` |
| `fib_bisim_from_fibre_fibrancy` | `comparison_bisim_from_fibre_fibrancy` |
| `fib_total_from_fibre_fibrancy` | `comparison_hereditary11_from_fibre_fibrancy` |
| `fibre_fibrancy_from_fib_bisim` | `fibre_fibrancy_from_comparison_bisim` |
| `fibre_fibrancy_from_fib_total` | `fibre_fibrancy_from_comparison_hereditary11` |

### fibrancy/comparison/local_boundary.ny

| Original | Current |
| --- | --- |
| `LeftCode` | `LeftImageCode` |
| `RightCode` | `RightImageCode` |
| `left_actual` | `left_observation` |
| `right_actual` | `right_observation` |

### fibrancy/comparison/long_spec.ny → fibrancy/comparison/forward_specs.ny

| Original | Current |
| --- | --- |
| `left_actual_at` | `forward_left_section` |
| `left_spec` | `forward_left_spec` |
| `right_actual_at` | `forward_right_section` |
| `right_spec` | `forward_right_spec` |

### fibrancy/comparison/mixed_observation_requests.ny

| Original | Current |
| --- | --- |
| `request_mark_actual` | `request_mark_witness` |
| `request_present` (constructor) | `request_existing` |

### fibrancy/comparison/native_identity_patch.ny → fibrancy/comparison/native_identity_replacement.ny

| Original | Current |
| --- | --- |
| `NativePatchBoundary` | `NativeReplacementBoundary` |
| `NativePatchFibre` | `NativeReplacementFibre` |
| `native_patch` | `native_replace` |
| `native_patch_fresh_child` | `native_replace_fresh_child` |
| `native_patch_fresh_left` | `native_replace_fresh_left` |
| `native_patch_fresh_right` | `native_replace_fresh_right` |
| `native_patch_present_child` | `native_replace_existing_child` |
| `native_patch_present_left` | `native_replace_existing_left` |
| `native_patch_present_right` | `native_replace_existing_right` |
| `native_patch_reversed` | `native_replace_reversed` |
| `native_patch_reversed_fresh_child` | `native_replace_reversed_fresh_child` |
| `native_patch_reversed_fresh_left` | `native_replace_reversed_fresh_left` |
| `native_patch_reversed_fresh_right` | `native_replace_reversed_fresh_right` |
| `native_patch_reversed_present_child` | `native_replace_reversed_existing_child` |
| `native_patch_reversed_present_left` | `native_replace_reversed_existing_left` |
| `native_patch_reversed_present_right` | `native_replace_reversed_existing_right` |

### fibrancy/comparison/native_identity_replacement.ny

| Original | Current |
| --- | --- |
| `native_replace_present_child` | `native_replace_existing_child` |
| `native_replace_present_left` | `native_replace_existing_left` |
| `native_replace_present_right` | `native_replace_existing_right` |
| `native_replace_reversed_present_child` | `native_replace_reversed_existing_child` |
| `native_replace_reversed_present_left` | `native_replace_reversed_existing_left` |
| `native_replace_reversed_present_right` | `native_replace_reversed_existing_right` |

### fibrancy/comparison/outer_criterion.ny

| Original | Current |
| --- | --- |
| `FibOuter11` | `ComparisonOuter11` |
| `fib_bisim_from11` | `comparison_bisim_from_outer11` |
| `fib_bisim_with_lifts` | `comparison_bisim_from_outer11_lifts` |

### fibrancy/comparison/outer_unit_reduction.ny → fibrancy/comparison/replacement_unit_reduction.ny

| Original | Current |
| --- | --- |
| `IdentityCode` | `IdentitySelfComparison` |
| `IdentityCodeOuterUnit` | `IdentityComparisonExtensionality` |
| `IdentityPatchUnit` | `IdentityReplacementUnit` |
| `IdentityPatchUnitReversed` | `IdentityReplacementUnitReversed` |
| `identity_patch` | `identity_replace` |
| `identity_patch_reduce` | `identity_replace_reduce` |
| `identity_patch_reduce_reversed` | `identity_replace_reduce_reversed` |
| `identity_patch_reversed` | `identity_replace_reversed` |

### fibrancy/comparison/prescribed_comparison_bridge.ny → fibrancy/comparison/given_comparison_bridge.ny

| Original | Current |
| --- | --- |
| `backward_step_lifts_from_replacement` | `backward_observation_lifts_from_replacement` |
| `forward_step_lifts_from_replacement` | `forward_observation_lifts_from_replacement` |

### fibrancy/comparison/prescribed_comparisons.ny → fibrancy/comparison/given_comparisons.ny

| Original | Current |
| --- | --- |
| `backward_prescribed_code` | `backward_given_code` |

### fibrancy/comparison/relative_calibration.ny → fibrancy/comparison/relative_identity_comparison.ny

| Original | Current |
| --- | --- |
| `backward_raw_calibration` | `backward_raw_identity_comparison` |
| `backward_relative_calibration` | `backward_relative_identity_comparison` |
| `backward_self_code` | `backward_self_comparison` |
| `backward_self_obs` | `backward_self_comparison_obs` |
| `forward_raw_calibration` | `forward_raw_identity_comparison` |
| `forward_relative_calibration` | `forward_relative_identity_comparison` |
| `forward_self_code` | `forward_self_comparison` |
| `forward_self_obs` | `forward_self_comparison_obs` |

### fibrancy/comparison/relative_code_patch.ny → fibrancy/comparison/replacement_families.ny

| Original | Current |
| --- | --- |
| `BackwardPatchFamily` | `BackwardReplacementFamily` |
| `BackwardPatchState` | `BackwardReplacementState` |
| `ForwardPatchFamily` | `ForwardReplacementFamily` |
| `ForwardPatchState` | `ForwardReplacementState` |
| `backward_code_state` | `backward_comparison_state` |
| `backward_patch_base` | `backward_replacement_base` |
| `backward_patch_first_law` | `backward_replacement_first_law` |
| `backward_patch_first_n` | `backward_replacement_first_n` |
| `backward_patch_n` | `backward_replacement_n` |
| `backward_patch_new` | `backward_replacement_new` |
| `backward_patch_old` | `backward_replacement_old` |
| `forward_code_state` | `forward_comparison_state` |
| `forward_patch_base` | `forward_replacement_base` |
| `forward_patch_first_law` | `forward_replacement_first_law` |
| `forward_patch_first_n` | `forward_replacement_first_n` |
| `forward_patch_n` | `forward_replacement_n` |
| `forward_patch_new` | `forward_replacement_new` |
| `forward_patch_old` | `forward_replacement_old` |

### fibrancy/comparison/reverse_obs.ny → fibrancy/comparison/backward_specs.ny

| Original | Current |
| --- | --- |
| `ReverseFibre` | `BackwardObsFibre` |
| `reverse_fibre_contr` | `backward_obs_fibre_contr` |
| `reverse_left_actual` | `backward_left_section` |
| `reverse_left_spec` | `backward_left_spec` |
| `reverse_right_actual` | `backward_right_section` |
| `reverse_right_spec` | `backward_right_spec` |

### fibrancy/comparison/reverse_selection_uniform.ny → fibrancy/comparison/backward_selection_uniform.ny

| Original | Current |
| --- | --- |
| `BackRequiredParam` | `BackwardRequiredParam` |
| `BackSelectionFamily` | `BackwardSelectionFamily` |
| `BackUniformSelection` | `BackwardUniformSelection` |
| `back_grid_cell` | `backward_grid_cell` |
| `back_grid_family_law` | `backward_grid_family_law` |
| `back_required_section` | `backward_required_section` |
| `back_required_to_choice` | `backward_required_to_choice` |
| `back_row_cell` | `backward_row_cell` |
| `back_row_family_law` | `backward_row_family_law` |
| `back_uniform_required` | `backward_uniform_required` |
| `back_uniform_selected` | `backward_uniform_selected` |
| `back_uniform_selection_path` | `backward_uniform_selection_path` |
| `back_uniform_selection_total` | `backward_uniform_selection_hereditary` |

### fibrancy/comparison/self_cancellation.ny

| Original | Current |
| --- | --- |
| `IdentityCodeState` | `IdentityComparisonState` |

### fibrancy/comparison/step_input_fibrancy.ny → fibrancy/comparison/observation_input_fibrancy.ny

| Original | Current |
| --- | --- |
| `forward_source_slice_total` | `forward_source_slice_hereditary` |
| `forward_step_input_fibrant` | `forward_observation_input_fibrant` |
| `forward_target_slice_total` | `forward_target_slice_hereditary` |

### fibrancy/comparison/symbolic_guarded_certificate.ny

| Original | Current |
| --- | --- |
| `ComparisonRealizations` | `ComparisonRealisations` |
| `MachineRealization` | `MachineRealisation` |
| `comparison_lifts_from_realizations` | `comparison_lifts_from_realisations` |
| `comparison_realizations_from_lifts` | `comparison_realisations_from_lifts` |
| `fillers_from_realization` | `fillers_from_realisation` |
| `realization_from_fillers` | `realisation_from_fillers` |
| `realize` (field) | `realise` |
| `realize_with_fillers` | `realise_with_fillers` |
| `reuse_law` (field) | `witness_law` |

### fibrancy/comparison/total_criterion.ny → fibrancy/comparison/hereditary_criterion.ny

| Original | Current |
| --- | --- |
| `FibTotal11` | `ComparisonHereditary11` |
| `Total11` | `Hereditary11` |
| `bisim_total11` | `bisim_from_hereditary11` |
| `fib_bisim_from_total` | `comparison_bisim_from_hereditary11` |
| `fib_total_from_bisim` | `comparison_hereditary11_from_bisim` |
| `total11_bridge` | `hereditary11_bridge` |
| `total11_from_bisim` | `hereditary11_from_bisim` |
| `total_left_over` | `hereditary_left_over` |
| `total_right_over` | `hereditary_right_over` |
| `total_transfer` | `hereditary_transfer` |

### fibrancy/comparison/unit_reflection.ny → fibrancy/comparison/replacement_unit_injectivity.ny

| Original | Current |
| --- | --- |
| `SelfPatch` | `self_replace_map` |
| `backward_eta_from_reflect` | `backward_eta_from_injective` |
| `backward_patch_map` | `backward_self_replace_map` |
| `backward_patch_reflects_n` | `backward_self_replace_injective_n` |
| `backward_reflect_from_eta` | `backward_injective_from_eta` |
| `backward_self_patch` | `backward_self_replace` |
| `backward_self_patch_observations` | `backward_self_replace_observations` |
| `backward_unit_from_reflect` | `backward_unit_from_injective` |
| `factor_reflects_from_unit` | `factor_injective_from_unit` |
| `forward_eta_from_reflect` | `forward_eta_from_injective` |
| `forward_patch_map` | `forward_self_replace_map` |
| `forward_patch_reflects_n` | `forward_self_replace_injective_n` |
| `forward_reflect_from_eta` | `forward_injective_from_eta` |
| `forward_self_patch` | `forward_self_replace` |
| `forward_self_patch_observations` | `forward_self_replace_observations` |
| `forward_unit_from_reflect` | `forward_unit_from_injective` |
| `left_inverse_from_reflection` | `left_inverse_from_injective` |
| `reflect_from_left_inverse` | `injective_from_left_inverse` |
| `self_patch_reflects` | `self_replace_injective` |
| `self_patch_reflects_n` | `self_replace_injective_n` |

### fibrancy/examples/back_child_fill.ny → fibrancy/examples/backward_child_fill.ny

| Original | Current |
| --- | --- |
| `BackPick` | `BackwardPick` |
| `back_child_at` | `backward_child_at` |
| `back_child_at_value` | `backward_child_at_value` |
| `back_child_obs_fill` | `backward_child_obs_fill` |
| `back_child_section_fill` | `backward_child_section_fill` |
| `back_first_step` | `backward_first_observations` |
| `back_pick_path` | `backward_pick_path` |
| `back_pick_required` | `backward_pick_required` |
| `back_pick_selected` | `backward_pick_selected` |
| `back_second_step` | `backward_second_observations` |
| `back_selected_relative` | `backward_selected_relative` |
| `back_step_bridge_fill` | `backward_observations_bridge_fill` |

### fibrancy/examples/back_cross_child.ny → fibrancy/examples/backward_cross_child.ny

| Original | Current |
| --- | --- |
| `BackChoice` | `BackwardChoice` |
| `BackSpecAInput` | `BackwardSpecAInput` |
| `BackSpecBInput` | `BackwardSpecBInput` |
| `back_choice_child` | `backward_choice_child` |
| `back_choice_inverse` | `backward_choice_inverse` |
| `back_choice_required` | `backward_choice_required` |
| `back_choice_required_a` | `backward_choice_required_a` |
| `back_choice_selected` | `backward_choice_selected` |
| `back_choice_selected_a` | `backward_choice_selected_a` |
| `back_choice_side` | `backward_choice_side` |
| `back_choice_side_fill` | `backward_choice_side_fill` |
| `back_choice_value` | `backward_choice_value` |
| `back_cross_child_at` | `backward_cross_child_at` |

### fibrancy/examples/back_cross_selection.ny → fibrancy/examples/backward_cross_selection.ny

| Original | Current |
| --- | --- |
| `BackChoiceFibre` | `BackwardChoiceFibre` |
| `BackChoiceGrid` | `BackwardChoiceGrid` |
| `BackChoiceParam` | `BackwardChoiceParam` |
| `BackChoiceRow` | `BackwardChoiceRow` |
| `BackChoiceRowParam` | `BackwardChoiceRowParam` |
| `BackCrossA` | `BackwardCrossA` |
| `BackCrossB` | `BackwardCrossB` |
| `BackCrossSelection` | `BackwardCrossSelection` |
| `back_choice_fibre_contr` | `backward_choice_fibre_contr` |
| `back_choice_fibre_required` | `backward_choice_fibre_required` |
| `back_choice_fibre_selected` | `backward_choice_fibre_selected` |
| `back_choice_fibre_selected_law` | `backward_choice_fibre_selected_law` |
| `back_choice_from_fibre` | `backward_choice_from_fibre` |
| `back_choice_grid_contr` | `backward_choice_grid_contr` |
| `back_choice_grid_path` | `backward_choice_grid_path` |
| `back_choice_grid_selected` | `backward_choice_grid_selected` |
| `back_choice_row_contr` | `backward_choice_row_contr` |
| `back_choice_row_selected` | `backward_choice_row_selected` |
| `back_cross_inverse` | `backward_cross_inverse` |
| `back_cross_row0` | `backward_cross_row0` |
| `back_cross_row1` | `backward_cross_row1` |
| `back_cross_row2` | `backward_cross_row2` |
| `back_cross_selection_child` | `backward_cross_selection_child` |
| `back_cross_selection_contr` | `backward_cross_selection_contr` |
| `back_cross_selection_path` | `backward_cross_selection_path` |
| `back_cross_selection_required` | `backward_cross_selection_required` |
| `back_cross_selection_selected` | `backward_cross_selection_selected` |

### fibrancy/examples/back_direction_fill.ny → fibrancy/examples/backward_direction_fill.ny

| Original | Current |
| --- | --- |
| `BackSpecState` | `BackwardSpecState` |
| `BackSquareState` | `BackwardSquareState` |
| `BackSquareType` | `BackwardSquareType` |
| `back_cross_left_fill` | `backward_cross_left_fill` |
| `back_cross_params` | `backward_cross_params` |
| `back_cross_right_fill` | `backward_cross_right_fill` |
| `back_cross_side_x0` | `backward_cross_side_x0` |
| `back_cross_side_x1` | `backward_cross_side_x1` |
| `back_cross_side_y0` | `backward_cross_side_y0` |
| `back_cross_side_y1` | `backward_cross_side_y1` |
| `back_cross_x0` | `backward_cross_x0` |
| `back_cross_x1` | `backward_cross_x1` |
| `back_cross_y0` | `backward_cross_y0` |
| `back_cross_y1` | `backward_cross_y1` |
| `back_face_x0` | `backward_face_x0` |
| `back_face_x1` | `backward_face_x1` |
| `back_face_y0` | `backward_face_y0` |
| `back_face_y1` | `backward_face_y1` |
| `back_first_left` | `backward_first_left` |
| `back_first_right` | `backward_first_right` |
| `back_forget_boundary` | `backward_forget_boundary` |
| `back_left_at` | `backward_left_at` |
| `back_left_edge` | `backward_left_edge` |
| `back_long_left_fill` | `backward_left_fill` |
| `back_long_right_fill` | `backward_right_fill` |
| `back_right_at` | `backward_right_at` |
| `back_right_edge` | `backward_right_edge` |
| `back_second_left` | `backward_second_left` |
| `back_second_right` | `backward_second_right` |
| `back_side_x0` | `backward_side_x0` |
| `back_side_x1` | `backward_side_x1` |
| `back_side_y0` | `backward_side_y0` |
| `back_side_y1` | `backward_side_y1` |
| `back_square_swap` | `backward_square_swap` |
| `back_swap_square` | `backward_swap_square` |
| `back_swap_twice` | `backward_swap_twice` |

### fibrancy/examples/back_square_fill.ny → fibrancy/examples/backward_square_fill.ny

| Original | Current |
| --- | --- |
| `BackSndFamily` | `BackwardSndFamily` |
| `BackSquareFst` | `BackwardSquareFst` |
| `BackSquareSnd` | `BackwardSquareSnd` |
| `back_first_direction_law` | `backward_first_direction_law` |
| `back_second_direction_law` | `backward_second_direction_law` |
| `fill_back_square` | `fill_backward_square` |
| `fill_back_square_fst` | `fill_backward_square_fst` |
| `fill_back_square_snd` | `fill_backward_square_snd` |
| `fill_back_square_snd_at` | `fill_backward_square_snd_at` |

### fibrancy/examples/back_square_selection.ny → fibrancy/examples/backward_square_selection.ny

| Original | Current |
| --- | --- |
| `BackPickAt` | `BackwardPickAt` |
| `BackPickBoundary` | `BackwardPickBoundary` |
| `BackPickSquare` | `BackwardPickSquare` |
| `BackRequiredBoundary` | `BackwardRequiredBoundary` |
| `BackRequiredSquare` | `BackwardRequiredSquare` |
| `back_inverse_boundary` | `backward_inverse_boundary` |
| `back_pick_at_required` | `backward_pick_at_required` |
| `back_pick_at_selected` | `backward_pick_at_selected` |
| `back_pick_contr_at` | `backward_pick_contr_at` |
| `back_pick_square_contr` | `backward_pick_square_contr` |
| `back_pick_square_path` | `backward_pick_square_path` |
| `back_pick_square_selected` | `backward_pick_square_selected` |
| `back_required_selected_path` | `backward_required_selected_path` |
| `back_required_square` | `backward_required_square` |
| `back_selected_square` | `backward_selected_square` |
| `back_square_selection_transport` | `backward_square_selection_transport` |

### fibrancy/examples/direction_fill.ny → fibrancy/examples/forward_direction_fill.ny

| Original | Current |
| --- | --- |
| `SpecInput` | `ForwardSpecInput` |
| `SpecState` | `ForwardSpecState` |
| `SquareState` | `ForwardSquareState` |
| `SquareType` | `ForwardSquareType` |
| `child_side_fill` | `forward_child_side_fill` |
| `child_side_state` | `forward_child_side_state` |
| `cross_child` | `forward_cross_child` |
| `cross_left_fill` | `forward_cross_left_fill` |
| `cross_params` | `forward_cross_params` |
| `cross_right_fill` | `forward_cross_right_fill` |
| `cross_side_x0` | `forward_cross_side_x0` |
| `cross_side_x1` | `forward_cross_side_x1` |
| `cross_side_y0` | `forward_cross_side_y0` |
| `cross_side_y1` | `forward_cross_side_y1` |
| `cross_x0` | `forward_cross_x0` |
| `cross_x1` | `forward_cross_x1` |
| `cross_y0` | `forward_cross_y0` |
| `cross_y1` | `forward_cross_y1` |
| `face_x0` | `forward_face_x0` |
| `face_x1` | `forward_face_x1` |
| `face_y0` | `forward_face_y0` |
| `face_y1` | `forward_face_y1` |
| `first_step` | `forward_first_observations` |
| `forget_boundary` | `forward_forget_boundary` |
| `left_at` | `forward_left_at` |
| `left_edge` | `forward_left_edge` |
| `long_child_fill` | `forward_child_fill` |
| `long_left_fill` | `forward_left_fill` |
| `long_right_fill` | `forward_right_fill` |
| `right_at` | `forward_right_at` |
| `right_edge` | `forward_right_edge` |
| `second_step` | `forward_second_observations` |
| `side_x0` | `forward_side_x0` |
| `side_x1` | `forward_side_x1` |
| `side_y0` | `forward_side_y0` |
| `side_y1` | `forward_side_y1` |
| `spec_child` | `forward_spec_child` |
| `square_swap` | `forward_square_swap` |
| `step_bridge_fill` | `forward_observations_bridge_fill` |
| `swap_square` | `forward_swap_square` |
| `swap_twice` | `forward_swap_twice` |

### fibrancy/examples/lift_presentation_examples.ny

| Original | Current |
| --- | --- |
| `actual_lift_presentation` | `compatible_section_lift_presentation` |
| `actual_presented_fibrant` | `compatible_section_presented_fibrant` |

### fibrancy/examples/square15.ny → fibrancy/examples/forward_square_fill.ny

| Original | Current |
| --- | --- |
| `SndFamily` | `ForwardSndFamily` |
| `SquareFst` | `ForwardSquareFst` |
| `SquareSnd` | `ForwardSquareSnd` |
| `fill_square` | `fill_forward_square` |
| `fill_square_fst` | `fill_forward_square_fst` |
| `fill_square_snd` | `fill_forward_square_snd` |
| `first_direction_law` | `forward_first_direction_law` |
| `second_direction_law` | `forward_second_direction_law` |

### fibrancy/foundations/bridge_iso.ny → fibrancy/foundations/bridge_equivalence.ny

| Original | Current |
| --- | --- |
| `next` | `bridge_equiv` |

### fibrancy/foundations/inner_contract.ny → fibrancy/foundations/inner_contraction.ny

| Original | Current |
| --- | --- |
| `inner_total` | `hereditary_from_inner_contr` |
| `total_fibrant` | `fibrant_from_hereditary` |
| `total_inner` | `inner_contr_from_hereditary` |
| `total_inner_retract` | `hereditary_inner_retract` |

### fibrancy/foundations/transfer.ny → fibrancy/foundations/fibrancy_transfer.ny

| Original | Current |
| --- | --- |
| `FibIso` | `FibrancyComparison` |
| `FibIsoWithNext` | `FibrancyComparisonWithBridgeEquiv` |
| `NextIso` | `BridgeEquivInterface` |
| `next_interface` | `bridge_equiv_interface` |
| `transfer` | `forward_transfer` |
| `transfer_compare` | `forward_comparison` |

### fibrancy/obstructions/certificate_realization_gap.ny → fibrancy/obstructions/certificate_realisation_gap.ny

| Original | Current |
| --- | --- |
| `no_generic_certificate_realizer` | `no_generic_certificate_realiser` |
| `no_selection_machine_realization` | `no_selection_machine_realisation` |

### fibrancy/obstructions/fixed_transport_obstruction.ny

| Original | Current |
| --- | --- |
| `OK` | `EitherZero` |
| `WAll` | `AllRelState` |
| `WDim` | `DimState` |
| `WRel` | `DRelState` |
| `WSquare` | `DSquareState` |
| `WStar` | `StarRelState` |
| `WStarSquare` | `StarSquareState` |
| `WUnit` | `UnitState` |
| `WeakFamily` | `TransportLiftFamily` |
| `WeakFib` | `TransportLiftStructure` |
| `WeakState` | `TransportLiftState` |
| `all_weak` | `all_transport_lift` |
| `no_fixed_rebase` | `no_fixed_endpoint_lift` |
| `no_fixed_transport` | `no_fixed_endpoint_transport` |
| `ok_zero` | `either_zero_right` |
| `star_square_weak` | `star_square_transport_lift` |
| `star_weak` | `star_transport_lift` |
| `weak_dim` | `dim_transport_lift` |
| `weak_drel` | `drel_transport_lift` |
| `weak_lifts` | `transport_lift_family_lifts` |
| `weak_square` | `dsquare_transport_lift` |
| `weak_unit` | `unit_transport_lift` |

### fibrancy/obstructions/joint_projection_obstruction.ny

| Original | Current |
| --- | --- |
| `fresh_present1` | `fresh_existing1` |
| `fresh_present2` | `fresh_existing2` |

### fibrancy/obstructions/marked_axis_probes.ny

| Original | Current |
| --- | --- |
| `edge_degenerate_present` | `edge_degenerate_existing` |
| `marked_edge_present` | `marked_edge_existing` |

### fibrancy/obstructions/observation_reflection.ny → fibrancy/obstructions/observation_injectivity.ny

| Original | Current |
| --- | --- |
| `FibreReflects` | `FibrewiseInjective` |
| `no_joint_observation_reflection` | `no_joint_observation_injectivity` |
| `no_root_observation_reflection` | `no_root_observation_injectivity` |
| `reflect_boundary` | `boundary_injective` |
| `reflect_n` | `boundary_injective_n` |
| `reflect_observer_bridge` | `observer_bridge_injective` |

### fibrancy/obstructions/relative_marked_decoder.ny

| Original | Current |
| --- | --- |
| `relative_marked_present_child` | `relative_marked_existing_child` |
| `relative_marked_present_label` | `relative_marked_existing_label` |

### fibrancy/obstructions/root_eta.ny

| Original | Current |
| --- | --- |
| `root_encode` | `RootCode` |

### fibrancy/obstructions/trace_reflection.ny → fibrancy/obstructions/trace_separation.ny

| Original | Current |
| --- | --- |
| `OuterThinAt` | `OuterSubsingletonAt` |
| `TraceReflectsAt` | `TraceSeparatesAt` |
| `backward_unit_from_thin` | `backward_unit_from_subsingleton` |
| `forward_unit_from_thin` | `forward_unit_from_subsingleton` |
| `no_root_trace_reflection` | `no_root_trace_separation` |
| `thin_contraction` | `contr_from_fill_and_subsingleton` |
| `thin_from_trace_reflection` | `subsingleton_from_trace_separation` |
| `trace_reflection_from_thin` | `trace_separation_from_subsingleton` |

### fibrancy/obstructions/unital_replacement_obstruction.ny

| Original | Current |
| --- | --- |
| `no_weak_unital_replacement` | `no_bridge_selection_unital_replacement` |

### fibrancy/obstructions/weak_hereditary_square.ny → fibrancy/obstructions/bridge_selection_square.ny

| Original | Current |
| --- | --- |
| `WHRel` | `SelRel` |
| `WHSquare` | `SelSquare` |
| `WHUnit` | `SelUnit` |
| `WeakHereditary` | `BridgeSelection` |
| `WeakHereditaryFamily` | `PointedBridgeSelectionFamily` |
| `WeakHereditaryState` | `PointedBridgeSelectionState` |
| `weak_fill0` | `bridge_selection_fill0` |
| `weak_fill1` | `bridge_selection_fill1` |
| `weak_fixed_replacement0` | `bridge_selection_fixed_replacement0` |
| `weak_replace0` | `bridge_selection_replace0` |
| `wh_base_bridge` | `sel_base_bridge` |
| `wh_edge` | `sel_edge` |
| `wh_rrel` | `sel_rrel` |
| `wh_rsquare` | `sel_rsquare` |
| `wh_unit` | `sel_unit` |

### fibrancy/obstructions/weak_total_square.ny → fibrancy/obstructions/bridge_selection_square.ny

| Original | Current |
| --- | --- |
| `WTRel` | `SelRel` |
| `WTSquare` | `SelSquare` |
| `WTUnit` | `SelUnit` |
| `WeakTotal` | `BridgeSelection` |
| `WeakTotalFamily` | `PointedBridgeSelectionFamily` |
| `WeakTotalState` | `PointedBridgeSelectionState` |
| `no_depth_one_lifts` | `no_dimension_one_lifts` |
| `no_depth_two_fill` | `no_dimension_two_fill` |
| `wt_base_bridge` | `sel_base_bridge` |
| `wt_edge` | `sel_edge` |
| `wt_rrel` | `sel_rrel` |
| `wt_rsquare` | `sel_rsquare` |
| `wt_unit` | `sel_unit` |

### fibrancy/tests/code_patch_probes.ny → fibrancy/tests/comparison_replacement_probes.ny

| Original | Current |
| --- | --- |
| `backward_patch_projection` | `backward_replacement_projection` |
| `forward_patch_projection` | `forward_replacement_projection` |

### fibrancy/tests/comparison_decomposition_probes.ny

| Original | Current |
| --- | --- |
| `backward_bridge_code` | `BackwardBridgeCode` |
| `forward_bridge_code` | `ForwardBridgeCode` |

### fibrancy/tests/comparison_tower_depths.ny → fibrancy/tests/comparison_tower_dimensions.ny

| Original | Current |
| --- | --- |
| `backward_depth0` | `backward_fill0` |
| `backward_depth1` | `backward_fill1` |
| `backward_depth2` | `backward_fill2` |
| `forward_depth0` | `forward_fill0` |
| `forward_depth1` | `forward_fill1` |
| `forward_depth2` | `forward_fill2` |

### fibrancy/tests/fixed_transport_probes.ny

| Original | Current |
| --- | --- |
| `backward_step_lifts0` | `backward_observation_lifts0` |
| `forward_step_lifts0` | `forward_observation_lifts0` |

### fibrancy/tests/fresh_alignment_probes.ny

| Original | Current |
| --- | --- |
| `back_direct_square_law` | `backward_direct_square_law` |
| `back_fixed_first_square_law` | `backward_fixed_first_square_law` |

### fibrancy/tests/negative_back_eta.ny → fibrancy/tests/negative_backward_eta.ny

| Original | Current |
| --- | --- |
| `back_fibre_round` | `bad_backward_eta` |

### fibrancy/tests/negative_fib_copy_eta.ny → fibrancy/tests/negative_fibrancy_eta.ny

| Original | Current |
| --- | --- |
| `fib_copy` | `eta_expand_fibrancy` |
| `fib_copy_eta` | `bad_fibrancy_eta` |

### fibrancy/tests/negative_native_identity_patch.ny → fibrancy/tests/negative_native_identity_replacement.ny

| Original | Current |
| --- | --- |
| `bad_native_identity_patch` | `bad_native_identity_replacement` |

### fibrancy/tests/rebase_probes.ny → fibrancy/tests/comparison_composition_probes.ny

| Original | Current |
| --- | --- |
| `copy_fib` | `copy_fibrancy` |
| `forward_copy_rebase` | `forward_copy_comparison` |

### fibrancy/tests/section_lift_probes.ny

| Original | Current |
| --- | --- |
| `unit_step_left` | `unit_observations_left` |
| `unit_step_right` | `unit_observations_right` |
| `unit_step_source` | `unit_observations_source` |
| `unit_total` | `unit_hereditary` |

### obstruction/tests/indexed.ny

| Original | Current |
| --- | --- |
| `Claim` | `IndexedBisimulationPrinciple` |
| `ForwardClaim` | `IndexedForwardLifting` |
| `collapse_total` | `contr_from_hereditary` |
| `forget_claim` | `forward_lifting_from_bisimulation` |
| `total_i` | `hereditary_i` |

### obstruction/tests/modal.ny

| Original | Current |
| --- | --- |
| `total_k` | `hereditary_k` |
| `total_unit` | `hereditary_unit` |

### obstruction/tests/repair.ny → obstruction/tests/selected_branch_criterion.ny

| Original | Current |
| --- | --- |
| `SourceUnique` | `UniqueSourcePartners` |
| `forward_right` | `unique_right_partner` |
| `forward_total` | `contr_from_hereditary_forward` |

### obstruction/tests/total.ny → obstruction/tests/hereditary.ny

| Original | Current |
| --- | --- |
| `Total` | `Hereditary` |
| `total_contr` | `hereditary_from_contr` |
