# Narya source inventory

Generated from tests.json at [23a49eb33af5](https://github.com/synthetic-research/hott/tree/23a49eb33af549a73ba7a787748f8f684e492129cce94215b0a87903d1f84174). The expected result is not an independently executed check; flags refer to the manifest's flag sets. This snapshot is not the authoritative executable manifest and must not replace tests.json. See [map](README.md).

## native

| Source | Mode | Expected outcome |
| --- | --- | --- |
| [tests/bad_beta.ny](../native/tests/bad_beta.ny) | hott | Reject: E0401 (`bad_beta`) |
| [tests/branch_collision.ny](../native/tests/branch_collision.ny) | parametric | Accept |
| [tests/J_core.ny](../native/tests/J_core.ny) | hott | Accept |
| [tests/J_strict.ny](../native/tests/J_strict.ny) | hott | Reject: E0401 (`J_strict`) |
| [tests/J_typal.ny](../native/tests/J_typal.ny) | hott | Accept |
| [tests/native_beta.ny](../native/tests/native_beta.ny) | hott | Accept |
| [tests/native_beta_reverse.ny](../native/tests/native_beta_reverse.ny) | hott | Accept |
| [tests/outer_fragment.ny](../native/tests/outer_fragment.ny) | parametric | Accept |
| [tests/tree_collision.ny](../native/tests/tree_collision.ny) | parametric | Accept |
| [tests/univalence.ny](../native/tests/univalence.ny) | hott | Accept |

## obstruction

| Source | Mode | Expected outcome |
| --- | --- | --- |
| [tests/branch_collision.ny](../obstruction/tests/branch_collision.ny) | parametric | Accept |
| [tests/hereditary.ny](../obstruction/tests/hereditary.ny) | parametric | Accept |
| [tests/indexed.ny](../obstruction/tests/indexed.ny) | parametric | Accept |
| [tests/indexed_modal.ny](../obstruction/tests/indexed_modal.ny) | modal | Accept |
| [tests/modal.ny](../obstruction/tests/modal.ny) | modal | Accept |
| [tests/negative.ny](../obstruction/tests/negative.ny) | modal | Reject: E0401 (`bad`) |
| [tests/outer11.ny](../obstruction/tests/outer11.ny) | parametric | Accept |
| [tests/outer_fragment.ny](../obstruction/tests/outer_fragment.ny) | parametric | Accept |
| [tests/selected_branch_criterion.ny](../obstruction/tests/selected_branch_criterion.ny) | parametric | Accept |
| [tests/tree_collision.ny](../obstruction/tests/tree_collision.ny) | parametric | Accept |

## fibrancy

| Source | Mode | Expected outcome |
| --- | --- | --- |
| [examples/backward_child_fill.ny](../fibrancy/examples/backward_child_fill.ny) | parametric | Accept |
| [examples/backward_cross_child.ny](../fibrancy/examples/backward_cross_child.ny) | parametric | Accept |
| [examples/backward_cross_selection.ny](../fibrancy/examples/backward_cross_selection.ny) | parametric | Accept |
| [examples/backward_direction_fill.ny](../fibrancy/examples/backward_direction_fill.ny) | parametric | Accept |
| [examples/backward_square_fill.ny](../fibrancy/examples/backward_square_fill.ny) | parametric | Accept |
| [examples/backward_square_selection.ny](../fibrancy/examples/backward_square_selection.ny) | parametric | Accept |
| [comparison/backward_transfer.ny](../fibrancy/comparison/backward_transfer.ny) | parametric | Accept |
| [comparison/backward.ny](../fibrancy/comparison/backward.ny) | parametric | Accept |
| [foundations/bridge_equivalence.ny](../fibrancy/foundations/bridge_equivalence.ny) | parametric | Accept |
| [foundations/contraction.ny](../fibrancy/foundations/contraction.ny) | parametric | Accept |
| [comparison/direct_backward.ny](../fibrancy/comparison/direct_backward.ny) | parametric | Accept |
| [comparison/direct_forward.ny](../fibrancy/comparison/direct_forward.ny) | parametric | Accept |
| [examples/forward_direction_fill.ny](../fibrancy/examples/forward_direction_fill.ny) | parametric | Accept |
| [comparison/eta_assembly.ny](../fibrancy/comparison/eta_assembly.ny) | parametric | Accept |
| [comparison/forward.ny](../fibrancy/comparison/forward.ny) | parametric | Accept |
| [boundary/compatible_sections.ny](../fibrancy/boundary/compatible_sections.ny) | parametric | Accept |
| [comparison/canonical_boundaries.ny](../fibrancy/comparison/canonical_boundaries.ny) | parametric | Accept |
| [foundations/inner_contraction.ny](../fibrancy/foundations/inner_contraction.ny) | parametric | Accept |
| [comparison/inner_criterion.ny](../fibrancy/comparison/inner_criterion.ny) | parametric | Accept |
| [foundations/inverse.ny](../fibrancy/foundations/inverse.ny) | parametric | Accept |
| [foundations/dependent_equality.ny](../fibrancy/foundations/dependent_equality.ny) | parametric | Accept |
| [foundations/outer_graph_equivalence.ny](../fibrancy/foundations/outer_graph_equivalence.ny) | parametric | Accept |
| [comparison/local_boundary.ny](../fibrancy/comparison/local_boundary.ny) | parametric | Accept |
| [comparison/forward_specs.ny](../fibrancy/comparison/forward_specs.ny) | parametric | Accept |
| [tests/negative_backward_eta.ny](../fibrancy/tests/negative_backward_eta.ny) | parametric | Reject: E0401 (`bad_backward_eta`) |
| [tests/negative_boundary.ny](../fibrancy/tests/negative_boundary.ny) | parametric | Reject: E0401 (`wrong_boundary`) |
| [tests/negative_forward_eta.ny](../fibrancy/tests/negative_forward_eta.ny) | parametric | Reject: E0401 (`bad_forward_eta`) |
| [comparison/observations.ny](../fibrancy/comparison/observations.ny) | parametric | Accept |
| [comparison/outer_criterion.ny](../fibrancy/comparison/outer_criterion.ny) | parametric | Accept |
| [foundations/outer_fragment.ny](../fibrancy/foundations/outer_fragment.ny) | parametric | Accept |
| [comparison/relative_lifts.ny](../fibrancy/comparison/relative_lifts.ny) | parametric | Accept |
| [boundary/hereditary_retract.ny](../fibrancy/boundary/hereditary_retract.ny) | parametric | Accept |
| [comparison/lift_alignment.ny](../fibrancy/comparison/lift_alignment.ny) | parametric | Accept |
| [comparison/backward_specs.ny](../fibrancy/comparison/backward_specs.ny) | parametric | Accept |
| [obstructions/root_eta.ny](../fibrancy/obstructions/root_eta.ny) | parametric | Accept |
| [obstructions/relative_marked_decoder.ny](../fibrancy/obstructions/relative_marked_decoder.ny) | parametric | Accept |
| [obstructions/relative_marked_square.ny](../fibrancy/obstructions/relative_marked_square.ny) | parametric | Accept |
| [comparison/selections.ny](../fibrancy/comparison/selections.ny) | parametric | Accept |
| [examples/forward_square_fill.ny](../fibrancy/examples/forward_square_fill.ny) | parametric | Accept |
| [boundary/hereditary_assembly.ny](../fibrancy/boundary/hereditary_assembly.ny) | parametric | Accept |
| [comparison/hereditary_criterion.ny](../fibrancy/comparison/hereditary_criterion.ny) | parametric | Accept |
| [foundations/fibrancy_transfer.ny](../fibrancy/foundations/fibrancy_transfer.ny) | parametric | Accept |
| [boundary/hereditary_inhabitance.ny](../fibrancy/boundary/hereditary_inhabitance.ny) | parametric | Accept |
| [boundary/boundary_tower.ny](../fibrancy/boundary/boundary_tower.ny) | parametric | Accept |
| [comparison/comparison_tower.ny](../fibrancy/comparison/comparison_tower.ny) | parametric | Accept |
| [tests/comparison_tower_dimensions.ny](../fibrancy/tests/comparison_tower_dimensions.ny) | parametric | Accept |
| [comparison/backward_selection_uniform.ny](../fibrancy/comparison/backward_selection_uniform.ny) | parametric | Accept |
| [boundary/hereditary_presentation.ny](../fibrancy/boundary/hereditary_presentation.ny) | parametric | Accept |
| [boundary/uniform_selection.ny](../fibrancy/boundary/uniform_selection.ny) | parametric | Accept |
| [boundary/boundary_axes.ny](../fibrancy/boundary/boundary_axes.ny) | parametric | Accept |
| [boundary/boundary_rep.ny](../fibrancy/boundary/boundary_rep.ny) | parametric | Accept |
| [comparison/observation_families.ny](../fibrancy/comparison/observation_families.ny) | parametric | Accept |
| [boundary/product_boundary.ny](../fibrancy/boundary/product_boundary.ny) | parametric | Accept |
| [tests/projection_axes.ny](../fibrancy/tests/projection_axes.ny) | parametric | Accept |
| [boundary/split_sections.ny](../fibrancy/boundary/split_sections.ny) | parametric | Accept |
| [boundary/boundary_decoration.ny](../fibrancy/boundary/boundary_decoration.ny) | parametric | Accept |
| [boundary/fresh_boundary.ny](../fibrancy/boundary/fresh_boundary.ny) | parametric | Accept |
| [tests/fresh_child_probes.ny](../fibrancy/tests/fresh_child_probes.ny) | parametric | Accept |
| [comparison/fresh_child_uniform.ny](../fibrancy/comparison/fresh_child_uniform.ny) | parametric | Accept |
| [tests/fresh_local_probes.ny](../fibrancy/tests/fresh_local_probes.ny) | parametric | Accept |
| [comparison/fresh_local_uniform.ny](../fibrancy/comparison/fresh_local_uniform.ny) | parametric | Accept |
| [obstructions/joint_projection_obstruction.ny](../fibrancy/obstructions/joint_projection_obstruction.ny) | parametric | Accept |
| [tests/fresh_alignment_probes.ny](../fibrancy/tests/fresh_alignment_probes.ny) | parametric | Accept |
| [comparison/fresh_first_factor.ny](../fibrancy/comparison/fresh_first_factor.ny) | parametric | Accept |
| [comparison/fresh_backward_alignment.ny](../fibrancy/comparison/fresh_backward_alignment.ny) | parametric | Accept |
| [boundary/parameter_factor.ny](../fibrancy/boundary/parameter_factor.ny) | parametric | Accept |
| [boundary/parameter_selection.ny](../fibrancy/boundary/parameter_selection.ny) | parametric | Accept |
| [comparison/comparison_decomposition.ny](../fibrancy/comparison/comparison_decomposition.ny) | parametric | Accept |
| [tests/comparison_decomposition_probes.ny](../fibrancy/tests/comparison_decomposition_probes.ny) | parametric | Accept |
| [comparison/given_comparisons.ny](../fibrancy/comparison/given_comparisons.ny) | parametric | Accept |
| [boundary/dependent_boundary.ny](../fibrancy/boundary/dependent_boundary.ny) | parametric | Accept |
| [boundary/dependent_sections.ny](../fibrancy/boundary/dependent_sections.ny) | parametric | Accept |
| [boundary/closed_lift_presentation.ny](../fibrancy/boundary/closed_lift_presentation.ny) | parametric | Accept |
| [comparison/diagonal_lifts.ny](../fibrancy/comparison/diagonal_lifts.ny) | parametric | Accept |
| [examples/lift_presentation_examples.ny](../fibrancy/examples/lift_presentation_examples.ny) | parametric | Accept |
| [tests/negative_fibrancy_eta.ny](../fibrancy/tests/negative_fibrancy_eta.ny) | parametric | Reject: E0401 (`bad_fibrancy_eta`) |
| [comparison/tower_lifts.ny](../fibrancy/comparison/tower_lifts.ny) | parametric | Accept |
| [boundary/section_lifts.ny](../fibrancy/boundary/section_lifts.ny) | parametric | Accept |
| [comparison/forward_observation_lifts.ny](../fibrancy/comparison/forward_observation_lifts.ny) | parametric | Accept |
| [obstructions/section_lift_obstruction.ny](../fibrancy/obstructions/section_lift_obstruction.ny) | parametric | Accept |
| [tests/section_lift_probes.ny](../fibrancy/tests/section_lift_probes.ny) | parametric | Accept |
| [boundary/fibrant_slices.ny](../fibrancy/boundary/fibrant_slices.ny) | parametric | Accept |
| [boundary/fibrant_sigma.ny](../fibrancy/boundary/fibrant_sigma.ny) | parametric | Accept |
| [boundary/fibrant_pi.ny](../fibrancy/boundary/fibrant_pi.ny) | parametric | Accept |
| [boundary/fibrant_domain.ny](../fibrancy/boundary/fibrant_domain.ny) | parametric | Accept |
| [boundary/section_coherence.ny](../fibrancy/boundary/section_coherence.ny) | parametric | Accept |
| [boundary/fibrant_split.ny](../fibrancy/boundary/fibrant_split.ny) | parametric | Accept |
| [comparison/observation_input_fibrancy.ny](../fibrancy/comparison/observation_input_fibrancy.ny) | parametric | Accept |
| [comparison/forward_observation_fibrant.ny](../fibrancy/comparison/forward_observation_fibrant.ny) | parametric | Accept |
| [comparison/backward_observation_fibrant.ny](../fibrancy/comparison/backward_observation_fibrant.ny) | parametric | Accept |
| [tests/fibrant_section_probes.ny](../fibrancy/tests/fibrant_section_probes.ny) | parametric | Accept |
| [boundary/fixed_endpoint_transport.ny](../fibrancy/boundary/fixed_endpoint_transport.ny) | parametric | Accept |
| [boundary/split_lifts.ny](../fibrancy/boundary/split_lifts.ny) | parametric | Accept |
| [comparison/forward_observation_fixed_lifts.ny](../fibrancy/comparison/forward_observation_fixed_lifts.ny) | parametric | Accept |
| [comparison/backward_observation_fixed_lifts.ny](../fibrancy/comparison/backward_observation_fixed_lifts.ny) | parametric | Accept |
| [obstructions/fixed_transport_obstruction.ny](../fibrancy/obstructions/fixed_transport_obstruction.ny) | parametric | Accept |
| [tests/fixed_transport_probes.ny](../fibrancy/tests/fixed_transport_probes.ny) | parametric | Accept |
| [comparison/identity_comparison.ny](../fibrancy/comparison/identity_comparison.ny) | parametric | Accept |
| [comparison/comparison_composition.ny](../fibrancy/comparison/comparison_composition.ny) | parametric | Accept |
| [comparison/identity_action_tower.ny](../fibrancy/comparison/identity_action_tower.ny) | parametric | Accept |
| [tests/comparison_composition_probes.ny](../fibrancy/tests/comparison_composition_probes.ny) | parametric | Accept |
| [tests/negative_comparison_unit.ny](../fibrancy/tests/negative_comparison_unit.ny) | parametric | Reject: E0401 (`bad_comparison_unit`) |
| [comparison/cancellation_coherence.ny](../fibrancy/comparison/cancellation_coherence.ny) | parametric | Accept |
| [comparison/comparison_observations.ny](../fibrancy/comparison/comparison_observations.ny) | parametric | Accept |
| [comparison/comparison_endpoint_replacement.ny](../fibrancy/comparison/comparison_endpoint_replacement.ny) | parametric | Accept |
| [comparison/replacement_families.ny](../fibrancy/comparison/replacement_families.ny) | parametric | Accept |
| [tests/comparison_replacement_probes.ny](../fibrancy/tests/comparison_replacement_probes.ny) | parametric | Accept |
| [comparison/fibrancy_endpoint_replacement.ny](../fibrancy/comparison/fibrancy_endpoint_replacement.ny) | parametric | Accept |
| [comparison/endpoint_replacement.ny](../fibrancy/comparison/endpoint_replacement.ny) | parametric | Accept |
| [comparison/endpoint_replacement_tower.ny](../fibrancy/comparison/endpoint_replacement_tower.ny) | parametric | Accept |
| [boundary/endpoint_pack.ny](../fibrancy/boundary/endpoint_pack.ny) | parametric | Accept |
| [boundary/endpoint_axes.ny](../fibrancy/boundary/endpoint_axes.ny) | parametric | Accept |
| [boundary/given_endpoints.ny](../fibrancy/boundary/given_endpoints.ny) | parametric | Accept |
| [comparison/endpoint_pack_comparison.ny](../fibrancy/comparison/endpoint_pack_comparison.ny) | parametric | Accept |
| [boundary/fibrewise_self_product.ny](../fibrancy/boundary/fibrewise_self_product.ny) | parametric | Accept |
| [comparison/self_cancellation.ny](../fibrancy/comparison/self_cancellation.ny) | parametric | Accept |
| [comparison/relative_identity_comparison.ny](../fibrancy/comparison/relative_identity_comparison.ny) | parametric | Accept |
| [comparison/identity_comparison_tower.ny](../fibrancy/comparison/identity_comparison_tower.ny) | parametric | Accept |
| [tests/negative_self_cancellation.ny](../fibrancy/tests/negative_self_cancellation.ny) | parametric | Reject: E0401 (`bad_self_cancellation`) |
| [boundary/weak_compatible_sections.ny](../fibrancy/boundary/weak_compatible_sections.ny) | parametric | Accept |
| [boundary/given_bridge.ny](../fibrancy/boundary/given_bridge.ny) | parametric | Accept |
| [comparison/given_comparison_bridge.ny](../fibrancy/comparison/given_comparison_bridge.ny) | parametric | Accept |
| [obstructions/bridge_selection_square.ny](../fibrancy/obstructions/bridge_selection_square.ny) | parametric | Accept |
| [boundary/fresh_input_pair.ny](../fibrancy/boundary/fresh_input_pair.ny) | parametric | Accept |
| [comparison/fresh_child_endpoints.ny](../fibrancy/comparison/fresh_child_endpoints.ny) | parametric | Accept |
| [boundary/direct_fresh_axes.ny](../fibrancy/boundary/direct_fresh_axes.ny) | parametric | Accept |
| [boundary/direct_fresh_parameters.ny](../fibrancy/boundary/direct_fresh_parameters.ny) | parametric | Accept |
| [comparison/cube_dimensions.ny](../fibrancy/comparison/cube_dimensions.ny) | parametric | Accept |
| [comparison/cube_recursive_first.ny](../fibrancy/comparison/cube_recursive_first.ny) | parametric | Accept |
| [comparison/cube_seed_assembly.ny](../fibrancy/comparison/cube_seed_assembly.ny) | parametric | Accept |
| [comparison/abstract_forward_transfer.ny](../fibrancy/comparison/abstract_forward_transfer.ny) | parametric | Accept |
| [comparison/abstract_forward_family.ny](../fibrancy/comparison/abstract_forward_family.ny) | parametric | Accept |
| [comparison/abstract_forward_bridge.ny](../fibrancy/comparison/abstract_forward_bridge.ny) | parametric | Accept |
| [comparison/abstract_forward_square.ny](../fibrancy/comparison/abstract_forward_square.ny) | parametric | Accept |
| [comparison/abstract_forward_cube.ny](../fibrancy/comparison/abstract_forward_cube.ny) | parametric | Accept |
| [comparison/abstract_forward_fill.ny](../fibrancy/comparison/abstract_forward_fill.ny) | parametric | Accept |
| [comparison/abstract_backward_transfer.ny](../fibrancy/comparison/abstract_backward_transfer.ny) | parametric | Accept |
| [comparison/abstract_backward_family.ny](../fibrancy/comparison/abstract_backward_family.ny) | parametric | Accept |
| [comparison/abstract_backward_grid.ny](../fibrancy/comparison/abstract_backward_grid.ny) | parametric | Accept |
| [comparison/abstract_backward_bridge.ny](../fibrancy/comparison/abstract_backward_bridge.ny) | parametric | Accept |
| [comparison/abstract_backward_square.ny](../fibrancy/comparison/abstract_backward_square.ny) | parametric | Accept |
| [comparison/abstract_backward_cube.ny](../fibrancy/comparison/abstract_backward_cube.ny) | parametric | Accept |
| [comparison/abstract_backward_fill.ny](../fibrancy/comparison/abstract_backward_fill.ny) | parametric | Accept |
| [comparison/abstract_backward_alignment.ny](../fibrancy/comparison/abstract_backward_alignment.ny) | parametric | Accept |
| [boundary/existing_axis_seeds.ny](../fibrancy/boundary/existing_axis_seeds.ny) | parametric | Accept |
| [comparison/abstract_existing_seeds.ny](../fibrancy/comparison/abstract_existing_seeds.ny) | parametric | Accept |
| [boundary/unital_replacement.ny](../fibrancy/boundary/unital_replacement.ny) | parametric | Accept |
| [comparison/unital_successor.ny](../fibrancy/comparison/unital_successor.ny) | parametric | Accept |
| [obstructions/unital_replacement_obstruction.ny](../fibrancy/obstructions/unital_replacement_obstruction.ny) | parametric | Accept |
| [comparison/replacement_fresh_unit.ny](../fibrancy/comparison/replacement_fresh_unit.ny) | parametric | Accept |
| [comparison/replacement_unit_reduction.ny](../fibrancy/comparison/replacement_unit_reduction.ny) | parametric | Accept |
| [comparison/native_identity_replacement.ny](../fibrancy/comparison/native_identity_replacement.ny) | parametric | Accept |
| [obstructions/observation_injectivity.ny](../fibrancy/obstructions/observation_injectivity.ny) | parametric | Accept |
| [comparison/replacement_unit_injectivity.ny](../fibrancy/comparison/replacement_unit_injectivity.ny) | parametric | Accept |
| [comparison/local_tuple_agreement.ny](../fibrancy/comparison/local_tuple_agreement.ny) | parametric | Accept |
| [comparison/recursive_tuple_trace.ny](../fibrancy/comparison/recursive_tuple_trace.ny) | parametric | Accept |
| [comparison/canonical_trace_tuple.ny](../fibrancy/comparison/canonical_trace_tuple.ny) | parametric | Accept |
| [comparison/mixed_observation_requests.ny](../fibrancy/comparison/mixed_observation_requests.ny) | parametric | Accept |
| [comparison/indexed_observation_clauses.ny](../fibrancy/comparison/indexed_observation_clauses.ny) | parametric | Accept |
| [comparison/guarded_clause_machine.ny](../fibrancy/comparison/guarded_clause_machine.ny) | parametric | Accept |
| [comparison/guarded_machine_faces.ny](../fibrancy/comparison/guarded_machine_faces.ny) | parametric | Accept |
| [comparison/guarded_existing_crossings.ny](../fibrancy/comparison/guarded_existing_crossings.ny) | parametric | Accept |
| [comparison/symbolic_guarded_certificate.ny](../fibrancy/comparison/symbolic_guarded_certificate.ny) | parametric | Accept |
| [obstructions/trace_separation.ny](../fibrancy/obstructions/trace_separation.ny) | parametric | Accept |
| [obstructions/certificate_realisation_gap.ny](../fibrancy/obstructions/certificate_realisation_gap.ny) | parametric | Accept |
| [obstructions/marked_axis_probes.ny](../fibrancy/obstructions/marked_axis_probes.ny) | parametric | Accept |
| [obstructions/named_square_code.ny](../fibrancy/obstructions/named_square_code.ny) | parametric | Accept |
| [comparison/marked_dependent_fields.ny](../fibrancy/comparison/marked_dependent_fields.ny) | parametric | Accept |
| [comparison/marked_corecursion.ny](../fibrancy/comparison/marked_corecursion.ny) | parametric | Accept |
| [tests/negative_named_square_fresh.ny](../fibrancy/tests/negative_named_square_fresh.ny) | parametric | Reject: E0401 (`bad_named_square_fresh`) |
| [tests/negative_native_identity_replacement.ny](../fibrancy/tests/negative_native_identity_replacement.ny) | parametric | Reject: E0401 (`bad_native_identity_replacement`) |
