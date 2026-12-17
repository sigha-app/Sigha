# The pruned kernel, second criterion: what fell

Kept: the fourteen arithmetic definitions (`zero_add_ax`, `succ_add_ax`,
`zero_mul_ax`, `succ_mul_ax`, `succ_congr`, `succ_lit`, `succ_inj`,
`succ_ne_zero`, `lit_ne`, `pow_zero`, `pow_succ`, `pow_zero_inv`,
`pow_succ_inv`, `pow_congr`) and ten logic rules (`refl`, `assume`,
`identity`, `subst_eq`, `convert`, `all_intro`, `imp_intro`, `and_intro`,
`le_intro`, `le_elim`). Twenty-four rules.

Deleted: every rule whose work is to turn one equality into another -
`sym`, `trans`, `add_congr`, `mul_congr` - and with them `all_elim`,
`induction`, `imp_elim`, the disjunction, the conjunctions' eliminations,
`false_elim`, the existentials, `eval_lit`, `z_intro`/`z_elim`,
`induction_on` and the ceiling's three.

Measured by `cargo test -p burhan --lib`: **214 tests pass, 227 fail,
1 ignored**, in 0.30 s.

## The first missing rule, by count

| missing rule | theorems that hit it first |
|---|---|
| `trans` | 83 |
| `add_congr` | 40 |
| `mul_congr` | 24 |
| `sym` | 20 |
| `z_intro` | 9 |
| `subst` | 9 |
| `induction_on` | 8 |
| `eval_lit` | 7 |
| `and_elim_right` | 6 |
| `exists_intro` | 6 |
| `other` | 4 |
| `and_elim_left` | 4 |
| `or_intro_left` | 3 |
| `z_elim` | 2 |
| `all_elim` | 1 |
| `prop_convert` | 1 |

## By module

| module | failures |
|---|---|
| `eisenstein` | 42 |
| `kraft` | 25 |
| `prove` | 22 |
| `tactics` | 11 |
| `artifact` | 10 |
| `kernel` | 7 |
| `catalogue` | 6 |
| `lattice` | 6 |
| `pi` | 6 |
| `zorder` | 6 |
| `attempt` | 5 |
| `data` | 5 |
| `tensor` | 5 |
| `affine` | 4 |
| `calc` | 4 |
| `close` | 4 |
| `eisenstein_nt` | 4 |
| `fraction` | 4 |
| `peano` | 4 |
| `sum` | 4 |
| `t2` | 4 |
| `z` | 4 |
| `gauss` | 3 |
| `metric` | 3 |
| `order` | 3 |
| `recorder` | 3 |
| `script` | 3 |
| `c3` | 2 |
| `contracts` | 2 |
| `close_dag` | 2 |
| `triangle` | 2 |
| `trig` | 2 |
| `divmod` | 1 |
| `parity` | 1 |
| `pua_policy` | 1 |

## Every failure: module, theorem, the rule it needed first

| module | theorem | missing rule |
|---|---|---|
| `affine` | `affine::tests::m_adjugate` | `z_intro` |
| `affine` | `affine::tests::m_registered` | `z_intro` |
| `affine` | `affine::tests::m_scaling` | `trans` |
| `affine` | `affine::tests::the_affine_point_action_composes_and_the_linear_action_preserves_differences` | `mul_congr` |
| `artifact` | `artifact::tests::a_binary_rule_can_reuse_one_premise` | `trans` |
| `artifact` | `artifact::tests::a_chain_written_down_as_it_is_built_replays_in_order` | `add_congr` |
| `artifact` | `artifact::tests::a_declared_assumption_a_step_uses_is_accepted` | `sym` |
| `artifact` | `artifact::tests::a_real_induction_uses_the_rule_and_convert` | `and_elim_right` |
| `artifact` | `artifact::tests::an_artifact_that_checks_says_what_it_proved` | `sym` |
| `artifact` | `artifact::tests::an_induction_case_for_an_unknown_constructor_is_refused` | `induction_on` |
| `artifact` | `artifact::tests::an_induction_whose_case_needs_the_hypothesis` | `trans` |
| `artifact` | `artifact::tests::an_induction_with_a_doubled_case_is_refused` | `induction_on` |
| `artifact` | `artifact::tests::an_induction_with_a_missing_case_is_refused` | `induction_on` |
| `artifact` | `artifact::tests::an_unlabelled_induction_premise_is_refused` | `induction_on` |
| `attempt` | `attempt::tests::a_goal_posed_at_a_position_is_rewritten_there_and_the_path_is_in_the_answer` | `other` |
| `attempt` | `attempt::tests::a_goal_the_list_cannot_close_stops_and_says_where` | `trans` |
| `attempt` | `attempt::tests::an_unfilled_witness_hole_stops_and_is_never_a_theorem` | `other` |
| `attempt` | `attempt::tests::the_layer_measured_on_the_tree` | `z_intro` |
| `attempt` | `attempt::tests::the_scope_reports_where_each_hypothesis_came_from` | `trans` |
| `c3` | `c3::sign_tests::the_sign_is_refuted_by_the_table` | `all_elim` |
| `c3` | `c3::tests::the_table_and_the_three_elements` | `sym` |
| `calc` | `calc::tests::a_false_statement_names_the_goal_nobody_closed` | `trans` |
| `calc` | `calc::tests::a_law_comes_back_with_steps_the_checker_replays` | `trans` |
| `calc` | `calc::tests::a_split_goal_reports_the_subgoal_that_stayed_open` | `trans` |
| `calc` | `calc::tests::the_steps_are_numbered_from_one_without_a_gap` | `trans` |
| `catalogue` | `catalogue::artifact_fingerprints::print_every_artifact` | `trans` |
| `catalogue` | `catalogue::printed_form_tests::every_printed_division_is_the_kernel_term` | `z_intro` |
| `catalogue` | `catalogue::tests::every_registered_theorem_arrives_with_a_statement` | `z_intro` |
| `catalogue` | `catalogue::tests::no_name_is_registered_twice` | `z_intro` |
| `catalogue` | `catalogue::tests::sharing_is_not_an_incomplete_derivation` | `trans` |
| `catalogue` | `catalogue::tests::the_table_names_every_module_and_each_one_builds` | `z_intro` |
| `close` | `close::tests::a_false_inequality_is_refused` | `trans` |
| `close` | `close::tests::a_hypothesis_is_discharged_and_not_left_hanging` | `trans` |
| `close` | `close::tests::the_five_that_stay_open` | `trans` |
| `close` | `close::tests::the_thirteen_that_close` | `trans` |
| `close_dag` | `close_dag::counts::seventeen_alone_and_eighteen_with_the_net` | `trans` |
| `close_dag` | `close_dag::tests::the_eighteen_as_a_dag` | `trans` |
| `contracts` | `contracts::tests::every_contract_proves_the_value_fits_its_field` | `add_congr` |
| `contracts` | `contracts::tests::the_contracts_are_the_sites_the_table_names` | `add_congr` |
| `data` | `data::probe::the_factorial_theorems_report_their_numbers` | `trans` |
| `data` | `data::tests::a_nullary_constructor_takes_its_own_case` | `induction_on` |
| `data` | `data::tests::a_step_that_is_not_the_case_it_belongs_to_is_refused` | `subst` |
| `data` | `data::tests::an_empty_type_has_no_cases_and_no_values` | `induction_on` |
| `data` | `data::tests::structural_induction_proves_that_length_of_append_nil_is_length` | `subst` |
| `divmod` | `divmod::nearest_tests::the_quotient_can_be_rounded_to_the_nearer_integer` | `sym` |
| `eisenstein` | `eisenstein::coordinate_division_measured::the_script_is_the_hand_written_derivation` | `exists_intro` |
| `eisenstein` | `eisenstein::measure_norm_mul_at_elements::the_general_multiplicativity` | `mul_congr` |
| `eisenstein` | `eisenstein::measure_norm_of_the_conjugate::the_mirror_keeps_the_norm` | `add_congr` |
| `eisenstein` | `eisenstein::measure_norm_respects_the_coordinates::the_norm_sees_equal_coordinates` | `z_elim` |
| `eisenstein` | `eisenstein::measure_quarter::the_bound_the_three_quarters_route_needs` | `sym` |
| `eisenstein` | `eisenstein::measure_quarter::the_two_pieces_alone` | `sym` |
| `eisenstein` | `eisenstein::measure_remainder_times_the_mirror::the_remainder_as_a_point` | `mul_congr` |
| `eisenstein` | `eisenstein::measure_sign::the_dominance` | `mul_congr` |
| `eisenstein` | `eisenstein::measure_three_quarters::the_additive_quarter_bound` | `add_congr` |
| `eisenstein` | `eisenstein::tests::a_doubled_term_is_two_times_it` | `add_congr` |
| `eisenstein` | `eisenstein::tests::a_nonzero_natural_is_a_successor` | `or_intro_left` |
| `eisenstein` | `eisenstein::tests::a_zero_element_has_zero_norm` | `trans` |
| `eisenstein` | `eisenstein::tests::align_handles_two_five_term_sums` | `add_congr` |
| `eisenstein` | `eisenstein::tests::an_element_times_its_conjugate_is_its_real_integer_norm` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::conjugation_fixes_one_and_sends_omega_to_its_inverse` | `add_congr` |
| `eisenstein` | `eisenstein::tests::conjugation_is_an_involution_on_signed_pairs` | `add_congr` |
| `eisenstein` | `eisenstein::tests::every_natural_is_zero_or_a_successor` | `or_intro_left` |
| `eisenstein` | `eisenstein::tests::every_pair_of_naturals_has_a_distance_and_a_norm` | `exists_intro` |
| `eisenstein` | `eisenstein::tests::every_point_has_a_corner` | `exists_intro` |
| `eisenstein` | `eisenstein::tests::the_cost_of_mul_is_three_products_is_measured_stage_by_stage` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_distance_is_one_number` | `trans` |
| `eisenstein` | `eisenstein::tests::the_gap_in_the_sharp_constant_is_four_mk` | `add_congr` |
| `eisenstein` | `eisenstein::tests::the_hand_proved_laws_are_measured_on_their_own` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_mixed_form_is_two_squares` | `add_congr` |
| `eisenstein` | `eisenstein::tests::the_mixed_region_is_under_a_third` | `sym` |
| `eisenstein` | `eisenstein::tests::the_norm_does_not_depend_on_the_order_of_the_pair` | `and_elim_left` |
| `eisenstein` | `eisenstein::tests::the_norm_does_not_move_under_minus_one` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_norm_does_not_move_under_omega` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_norm_does_not_move_under_the_other_units` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_norm_is_anisotropic_and_the_steps_are_these` | `and_elim_right` |
| `eisenstein` | `eisenstein::tests::the_order_of_the_three_products_is_measured` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_product_is_associative_on_the_element` | `trans` |
| `eisenstein` | `eisenstein::tests::the_real_coordinate_of_a_product_is_associative` | `trans` |
| `eisenstein` | `eisenstein::tests::the_region_distance_is_under_q_plus_k` | `add_congr` |
| `eisenstein` | `eisenstein::tests::the_same_sign_corner_needs_no_order_on_the_pair` | `mul_congr` |
| `eisenstein` | `eisenstein::tests::the_sharp_constant_is_attained` | `eval_lit` |
| `eisenstein` | `eisenstein::tests::the_sharp_region_is_under_a_third` | `add_congr` |
| `eisenstein` | `eisenstein::tests::the_sharp_step_cancels_the_denominator` | `subst` |
| `eisenstein` | `eisenstein::tests::the_unsigned_point_is_a_natural_pair` | `add_congr` |
| `eisenstein` | `eisenstein::tests::the_value_is_a_function_of_the_pair` | `trans` |
| `eisenstein` | `eisenstein::tests::the_w_coordinate_of_a_product_is_associative` | `trans` |
| `eisenstein` | `eisenstein::the_sign_is_what_the_bound_needs::the_branch_is_a_sign_and_the_forms_are_the_two_cases` | `mul_congr` |
| `eisenstein_nt` | `eisenstein_nt::one_mul_on_the_axiom_path::head_step_reads_one_mul_in_eighteen_steps` | `sym` |
| `eisenstein_nt` | `eisenstein_nt::tests::each_law_is_measured_on_its_own` | `mul_congr` |
| `eisenstein_nt` | `eisenstein_nt::tests::the_element_norm_is_one_witness_and_one_value` | `trans` |
| `eisenstein_nt` | `eisenstein_nt::tests::the_module_registers_every_theorem_it_proves` | `mul_congr` |
| `fraction` | `fraction::script_probe::fraction_symmetric_as_a_script` | `sym` |
| `fraction` | `fraction::tests::literal_equality_inequality_and_reflexivity_are_theorems` | `mul_congr` |
| `fraction` | `fraction::tests::operations_prove_that_their_denominator_is_the_positive_product` | `trans` |
| `fraction` | `fraction::tests::symbolic_equivalence_and_congruence_have_the_expected_closed_statements` | `sym` |
| `gauss` | `gauss::diagnose2::stage_by_stage_on_the_transport_terms` | `mul_congr` |
| `gauss` | `gauss::diagnose::which_step_loses_the_trace` | `add_congr` |
| `gauss` | `gauss::measure::the_transport_identity_at_the_new_normaliser` | `mul_congr` |
| `kernel` | `kernel::tests::a_capturing_substitution_renames_instead_of_refusing` | `subst` |
| `kernel` | `kernel::tests::a_ceiling_from_the_wrong_second_premise_is_refused` | `trans` |
| `kernel` | `kernel::tests::a_le_with_a_variable_witness_is_refused_by_le_intro` | `eval_lit` |
| `kernel` | `kernel::tests::a_premise_stated_in_a_convertible_form_is_accepted` | `induction_on` |
| `kernel` | `kernel::tests::a_premise_that_is_another_case_is_still_refused` | `induction_on` |
| `kernel` | `kernel::tests::a_true_ceiling_carries_the_premises_witnesses` | `eval_lit` |
| `kernel` | `kernel::tests::prop_convert_decides_by_normal_form_and_by_binder_name` | `prop_convert` |
| `kraft` | `kraft::tests::denominator_is_the_power_of_the_internal_node_count` | `trans` |
| `kraft` | `kraft::tests::denominator_is_two_to_the_unary_cap` | `trans` |
| `kraft` | `kraft::tests::excess_raise_is_closed` | `sym` |
| `kraft` | `kraft::tests::finite_tree_kraft_is_closed` | `trans` |
| `kraft` | `kraft::tests::independent_depth_list_append_is_closed` | `sym` |
| `kraft` | `kraft::tests::independent_depth_list_shift_is_closed` | `add_congr` |
| `kraft` | `kraft::tests::leaves_are_at_most_two_to_the_cap` | `trans` |
| `kraft` | `kraft::tests::sum_scale_is_closed` | `add_congr` |
| `kraft` | `kraft::tests::the_bridge_between_the_fold_and_the_leaf_depths` | `trans` |
| `kraft` | `kraft::tests::the_cap_addition_commutes` | `sym` |
| `kraft` | `kraft::tests::the_count_is_at_most_the_sum` | `trans` |
| `kraft` | `kraft::tests::the_count_of_a_shift` | `trans` |
| `kraft` | `kraft::tests::the_count_of_an_append` | `sym` |
| `kraft` | `kraft::tests::the_depth_list_lemmas_are_closed` | `sym` |
| `kraft` | `kraft::tests::the_sharp_bound_at_a_small_tree` | `trans` |
| `kraft` | `kraft::tests::the_sharp_bound_is_one_proof_on_eight_threads` | `trans` |
| `kraft` | `kraft::tests::the_sharp_bound_on_leaves` | `trans` |
| `kraft` | `kraft::tests::the_trusted_congruences_follow_from_substitution` | `sym` |
| `kraft` | `kraft::tests::the_unary_cap_measures_to_the_natural_count` | `sym` |
| `kraft` | `kraft::tests::the_weight_is_at_least_one` | `mul_congr` |
| `kraft` | `kraft::tests::two_to_the_cap_adds` | `add_congr` |
| `kraft` | `kraft::tests::two_to_the_cap_is_a_power_of_the_measure` | `add_congr` |
| `kraft` | `kraft::tests::two_to_the_cap_is_a_successor` | `mul_congr` |
| `kraft` | `kraft::tests::valid_depth_weight_doubles_when_the_cap_rises` | `and_elim_right` |
| `kraft` | `kraft::tests::weight_extension_respects_the_domain` | `trans` |
| `lattice` | `lattice::tests::form_of_one_and_omega_is_minus_one` | `trans` |
| `lattice` | `lattice::tests::the_form_is_the_norm_difference` | `trans` |
| `lattice` | `lattice::tests::the_form_on_the_diagonal_is_the_norm_doubled` | `trans` |
| `lattice` | `lattice::tests::the_form_vanishes_exactly_when_the_norm_adds` | `trans` |
| `lattice` | `lattice::tests::the_norm_of_a_difference_subtracts_the_form` | `trans` |
| `lattice` | `lattice::tests::the_norm_of_a_sum_carries_the_form` | `trans` |
| `metric` | `metric::measure_the_matrix_route::the_matrix_is_multiplicative` | `mul_congr` |
| `metric` | `metric::measure_the_matrix_route::the_norm_is_the_determinant` | `add_congr` |
| `metric` | `metric::tests::m_registered` | `add_congr` |
| `order` | `order::antisym_tests::two_bounds_add` | `add_congr` |
| `order` | `order::antisym_tests::two_numbers_each_at_most_the_other_are_the_same` | `add_congr` |
| `order` | `order::script_probe::le_refl_as_a_script` | `trans` |
| `parity` | `parity::script_probe::even_two_k_as_a_script` | `exists_intro` |
| `peano` | `peano::report_tests::a_product_is_zero_only_when_a_factor_is` | `and_elim_right` |
| `peano` | `peano::report_tests::every_section_is_printed_once_and_counts_its_rows` | `z_intro` |
| `peano` | `peano::script_probe::add_zero_as_a_script` | `trans` |
| `peano` | `peano::strong_induction_records::strong_induction_gives_forall_n_n_eq_n` | `and_elim_right` |
| `pi` | `pi::tests::a_kernel_theorem_is_a_proof_of_its_conclusion` | `trans` |
| `pi` | `pi::tests::a_kernel_universal_inhabits_a_pi` | `trans` |
| `pi` | `pi::tests::a_theorem_about_a_variable_is_not_a_proof_atom` | `trans` |
| `pi` | `pi::tests::a_theorem_that_is_not_a_universal_is_not_an_all_atom` | `trans` |
| `pi` | `pi::tests::applying_a_kernel_universal_instantiates_its_statement` | `trans` |
| `pi` | `pi::tests::the_recursor_eliminates_a_declared_value` | `or_intro_left` |
| `prove` | `prove::tests::a_definition_unfolds_inside_a_larger_goal` | `trans` |
| `prove` | `prove::tests::a_false_goal_is_not_accepted_by_conversion` | `trans` |
| `prove` | `prove::tests::a_goal_outside_the_fragment_is_not_proved` | `trans` |
| `prove` | `prove::tests::a_power_goal_lowers_to_the_kernel_relation` | `trans` |
| `prove` | `prove::tests::a_proof_checks_against_the_pi_type_the_layer_can_read` | `trans` |
| `prove` | `prove::tests::a_proposition_definition_is_notation_for_a_statement` | `other` |
| `prove` | `prove::tests::a_scripted_theorem_is_the_theorem_the_script_proves` | `trans` |
| `prove` | `prove::tests::an_implication_is_proved_under_its_antecedent` | `trans` |
| `prove` | `prove::tests::an_inequality_is_proved_through_the_rule_that_makes_one` | `trans` |
| `prove` | `prove::tests::an_inequality_proof_replays_from_its_artifact` | `trans` |
| `prove` | `prove::tests::applying_a_proved_goal_reaches_a_kernel_statement` | `trans` |
| `prove` | `prove::tests::every_proof_is_a_term_of_the_pi_layer` | `trans` |
| `prove` | `prove::tests::induction_closes_a_goal_through_the_kernel_rule` | `subst` |
| `prove` | `prove::tests::induction_refuses_a_goal_that_is_not_a_law` | `subst` |
| `prove` | `prove::tests::one_solved_goal_is_measured` | `trans` |
| `prove` | `prove::tests::prover_corpus_artifacts_replay` | `trans` |
| `prove` | `prove::tests::replay_distinguishes_declared_from_remaining_hypotheses` | `trans` |
| `prove` | `prove::tests::rewrite_library_artifacts_replay` | `trans` |
| `prove` | `prove::tests::the_chain_lengths_are_pinned` | `trans` |
| `prove` | `prove::tests::the_corpus_is_solved` | `trans` |
| `prove` | `prove::tests::the_definition_file_in_the_tree_is_proved` | `trans` |
| `prove` | `prove::tests::the_library_is_fourteen_laws_and_their_patterns_are_read_off_the_theorems` | `trans` |
| `pua_policy` | `pua_policy::tests::the_policy_has_a_minimum_independent_of_input_order` | `exists_intro` |
| `recorder` | `recorder::tests::an_unrecorded_premise_cannot_be_silently_omitted` | `sym` |
| `recorder` | `recorder::tests::shared_premises_keep_both_uses_but_one_record` | `trans` |
| `recorder` | `recorder::tests::the_three_states_of_a_derivation_are_named_and_only_one_emits` | `trans` |
| `script` | `script::tests::five_theorems_are_proved_by_script` | `trans` |
| `script` | `script::tests::the_json_form_and_the_text_form_are_the_same_script` | `trans` |
| `script` | `script::tests::the_migrated_theorem_costs_what_the_hand_built_proof_costs` | `trans` |
| `sum` | `sum::tests::a_numeral_evaluates_and_the_derivation_replays` | `add_congr` |
| `sum` | `sum::tests::a_sum_already_in_order_is_its_own_canonical_form` | `add_congr` |
| `sum` | `sum::tests::a_sum_sorts_and_the_proof_holds` | `add_congr` |
| `sum` | `sum::tests::two_orders_of_the_same_atoms_meet` | `add_congr` |
| `t2` | `t2::tests::a_numeral_identity_is_the_tensor_and_costs_eight` | `add_congr` |
| `t2` | `t2::tests::the_normal_form_is_measured` | `mul_congr` |
| `t2` | `t2::tests::the_sum_sort_is_measured_on_its_own` | `trans` |
| `t2` | `t2::tests::the_unit_coefficient_path_is_unchanged` | `add_congr` |
| `tactics` | `tactics::tests::a_backwards_rewrite_is_sym_at_the_leaf` | `trans` |
| `tactics` | `tactics::tests::a_leaf_that_uses_a_hypothesis_out_of_scope_is_refused` | `sym` |
| `tactics` | `tactics::tests::a_rewrite_on_the_left_puts_the_proved_side_first` | `trans` |
| `tactics` | `tactics::tests::a_rewrite_refuses_a_path_that_does_not_name_the_side` | `trans` |
| `tactics` | `tactics::tests::a_two_level_rewrite_on_the_right_is_the_same_derivation` | `trans` |
| `tactics` | `tactics::tests::open_refuses_a_branch_that_ignores_the_witness_and_a_theorem_that_is_not_an_exists` | `subst` |
| `tactics` | `tactics::tests::rewrite_in_is_exact_when_the_replacement_already_occurs` | `add_congr` |
| `tactics` | `tactics::tests::rewrite_in_reads_an_integer_equality_as_the_equation_behind_it` | `other` |
| `tactics` | `tactics::tests::rewrite_in_rewrites_the_node_the_path_names` | `add_congr` |
| `tactics` | `tactics::tests::the_three_deep_elim_chains_are_the_same_derivation` | `add_congr` |
| `tactics` | `tactics::tests::under_is_assume_then_imp_intro_and_nothing_else` | `sym` |
| `tensor` | `tensor::tests::signed_tensor_rank_lower_bound` | `subst` |
| `tensor` | `tensor::tests::signed_tensor_rank_upper_and_exact_bounds` | `subst` |
| `tensor` | `tensor::tests::the_pencil_is_the_ring_action_on_both_basis_vectors` | `mul_congr` |
| `tensor` | `tensor::tests::the_reduced_form_is_definite_and_the_steps_are_these` | `and_elim_right` |
| `tensor` | `tensor::tests::the_scaling_is_a_polynomial_identity` | `mul_congr` |
| `triangle` | `triangle::tests::the_identity_and_the_three_cases` | `add_congr` |
| `triangle` | `triangle::tests::upper_fold_keeps_the_two_mixed_corners` | `add_congr` |
| `trig` | `trig::tests::measure_the_law` | `add_congr` |
| `trig` | `trig::tests::the_two_angles_state_the_norm_against_the_sum` | `add_congr` |
| `z` | `z::script_probe::z_add_comm_as_a_script` | `trans` |
| `z` | `z::tests::the_product_does_not_depend_on_the_representative` | `z_elim` |
| `z` | `z::tests::the_product_formula_names_the_identity_it_should` | `z_intro` |
| `z` | `z::tests::the_product_with_zero_is_zero_and_with_minus_one_swaps_the_sides` | `add_congr` |
| `zorder` | `zorder::measure_distance_bounds::the_two_branches_of_the_distance` | `trans` |
| `zorder` | `zorder::tests::a_negated_integer_at_most_zero_is_at_least_zero` | `trans` |
| `zorder` | `zorder::tests::antisymmetry_is_closed_and_concludes_the_pair_equality` | `add_congr` |
| `zorder` | `zorder::tests::totality_is_a_closed_disjunction_of_the_two_orders` | `exists_intro` |
| `zorder` | `zorder::tests::transitivity_adds_the_two_witnesses` | `add_congr` |
| `zorder` | `zorder::the_direction_of_associativity::both_read_left_to_right` | `add_congr` |

# The statements that were files, and are now nothing

Every `Prop`-returning item in `crates/burhan/src` that stated something and had no
proof behind it was deleted on the owner's instruction, together with every file left
holding nothing a proof imports. The instruction was one sentence: nothing unproven
stays in the tree, and no list of what it said stays either. What went is not
recoverable from the tree; the history is where it lives if anyone wants it back.

# The catalogue gate, retired

Retired at the commit that carries this section. It was one of the nine checks
`cargo xtask tables --check` runs, and it was the one that passed by finding
nothing: `xtask catalogue --check` measured **0 theorems in 0 modules, 0
occurrences** and called that a match.

Its subject went with the old kernel, and the statements it pinned were deleted on the
owner's instruction. The census walked a per-module registry of derived theorems, and
that registry does not exist in this crate any more, so the gate had
nothing to compare against - `gates/catalogue.tsv` holds a header and no
rows, `gates/statements.tsv` the same, and a check that compares two empty files
reports success. A gate that exits 0 while measuring nothing is worse than a red
one, because red gets fixed and green gets trusted.

Two things were kept from it rather than dropped with it:

- **A pin that cannot be read is a hard failure.** `catalogue --check` used to read
  an absent `gates/statements.tsv` as zero rows, which is how an empty ledger could
  stand in for a match. It refuses now, and says which file it could not read. The
  command still runs; what is retired is the gate that called its silence a pass.
- **The statement fingerprint is still a live idea, in a place with a subject.** The
  claims matrix compares each theorem's statement, its cell's evidence and the
  fingerprint of every helper a proof is built from (`gates/matrix/helpers.tsv`), over
  the theorems the crate actually has. That is the part of the census that still has
  something to read, and it is already a check.

What is not kept is the per-module count of registered theorems. There are no
registered theorems to count: the proofs are scripts in `crates/burhan/library.proofs`,
and `probes --check` runs every one of them and compares the numbers each entry states.
