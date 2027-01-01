import Manin
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
import Lean.ProjFns

/- Enumerate imported project declarations, including generated ones. Use the
kernel environment for transitive axioms. Public statements are listed below
to make the remaining ordinary hypotheses visible in the report. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms : Array String := #[]
  let mut defs : Array String := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Manin).isPrefixOf m then
      roots := roots ++ md.constNames
      for ci in md.constants do
        if let .defnInfo info := ci then
          defs := defs.push info.name.toString
        if let .thmInfo info := ci then
          let n := info.name
          if !isPrivateName n && !env.isProjectionFn n && (← findDeclarationRangesCore? n).isSome then
            thms := thms.push n.toString
  let mut expected : Array String := #[]
  let mut expectedData : Array String := #[]
  for line in (← IO.FS.readFile "Dependencies.tsv").splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols[2]? == some "checked" then
      if cols[1]? == some "data" then
        expectedData := expectedData.push cols[4]!
      else
        expected := expected.push cols[4]!
  let extra := thms.filter fun n => !expected.contains n
  let missing := expected.filter fun n => !thms.contains n
  unless extra.isEmpty && missing.isEmpty do
    throwError "Unexpected theorem names {extra}, missing registered proofs {missing}"
  let missingData := expectedData.filter fun n => !defs.contains n
  unless missingData.isEmpty do
    throwError "Missing registered data definitions {missingData}"
  logInfo m!"Matched {thms.size} public theorem names and {expectedData.size} checked data definitions to the register"
  if roots.isEmpty then throwError "No Manin declarations found"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  -- More than one module can emit the same generated equation.
  let unique := roots.foldl (fun (ns : NameSet) n => ns.insert n) {}
  logInfo m!"Audited {unique.toList.length} distinct declarations in {roots.size} module entries. Axioms {s.axioms}"

  -- Print the designated reports as a batch. Use the closure already discovered
  -- by the stock collector, including private and generated declarations.
  let requested : Array Name := #[
    `Manin.count_asymptotic_of_truncation,
    `Manin.isCompact_dualSlice,
    `Manin.count_asymptotic_of_intervalTests_and_boxes,
    `Manin.count_and_closure_of_formula5,
    `Manin.jointLimit_of_chart,
    `Manin.sectionFour_of_localizedMeasures,
    `Manin.sectionFour_of_vagueProducts,
    `Manin.vagueProducts_of_translated,
    `Manin.sectionFour_of_translated_and_smoothing,
    `Manin.sectionFour_of_generators,
    `Manin.moving_and_compact_of_comparison,
    `Manin.commonLimits_of_comparison,
    `Manin.commonLimits_of_shiftedComparison,
    `Manin.movingFormula4_of_shiftedComparison,
    `Manin.commonLimits_of_adelicComparison,
    `Manin.movingFormula4_of_adelicComparison,
    `Manin.integral_groupWeight,
    `Manin.upper_of_groupBoundary,
    `Manin.commonLimits_of_periodComparison,
    `Manin.vagueSlice_of_translated,
    `Manin.tendsto_ray_series_of_power_saving,
    `Manin.tendsto_hecke_series,
    `Manin.uniform_place_bound,
    `Manin.exceptional_place_bound,
    `Manin.uniform_place_boxes,
    `Manin.tendsto_coprime_series,
    `Manin.tendsto_numberField_series,
    `Manin.tendsto_deleted_prime_series,
    `Manin.regularizedLimit_of_prime_contacts,
    `Manin.corrected_mass,
    `Manin.partitionVariationLE_limit,
    `Manin.partitionVariationLE_error,
    `Manin.regularProduct_perm,
    `Manin.regularProduct_cancel_localInverse,
    `Manin.atomicInverse_apply,
    `Manin.respectsLowerSets_of_tendsto,
    `Manin.kernelMeasure_orthant_of_uniformSetLimit,
    `Manin.eventually_ideal_sum_stable,
    `Manin.tendsto_corrected_action,
    `Manin.translated_limit_of_exhaustion,
    `Manin.exists_tensor_limit,
    `Manin.regularProduct_localInverse_expansion,
    `Manin.eventually_inverse_eq_ideal,
    `Manin.volumeBoxBound_of_majorants,
    `Manin.translatedMajorants_of_cylinders,
    `Manin.translated_twist_of_cylinders,
    `Manin.goodFactors_of_contacts,
    `Manin.finiteVolumeLimit_of_euler,
    `Manin.eulerIndexing_of_finsupp,
    `Manin.volumeBoxBound_of_cylinders,
    `Manin.twisted_limit_of_cylinders,
    `Manin.existsUnique_restricted_ambient,
    `Manin.restrictedMeasure_marginal,
    `Manin.restrictedMeasure_cylinderFormula,
    `Manin.volumeBoxBound_restricted,
    `Manin.twisted_limit_restricted,
    `Manin.prod_idealExponentEquiv,
    `Manin.finiteVolumeLimit_of_contacts,
    `Manin.log_idealNorm_eq_sum,
    `Manin.idealWeight_eq_prod,
    `Manin.volumeBoxBound_of_contacts,
    `Manin.twisted_volume_of_contacts,
    `Manin.exists_primeListing,
    `Manin.dvd_primeModulus_iff,
    `Manin.primeIndexEquiv_absNorm,
    `Manin.eulerCoordinate_of_rayClassEstimate,
    `Manin.eulerCoordinate_hecke,
    `Manin.validRow_arithmetic,
    `Manin.contactSeries_of_localEstimate,
    `Manin.volumeBoxBound_of_rows,
    `Manin.twisted_volume_of_rows,
    `Manin.validRow_of_primeSupport,
    `Manin.rayResidue_primeModulus_complex,
    `Manin.boxMeasure_eq_of_compact_tests,
    `Manin.tendsto_degreeOne_count,
    `Manin.rayResidue_largerModulus_complex,
    `Manin.hasProd_mass_of_contacts,
    `Manin.kernelMeasure_of_limit,
    `Manin.borelExpansion_of_fields,
    `Manin.volumeBoxBound_of_fields,
    `Manin.twisted_volume_of_fields,
    `Manin.twisted_volume_of_fields_zero,
    `Manin.hasSum_heckeCoeff,
    `Manin.hecke_cancellation_of_tate,
    `Manin.twistInput_of_tate,
    `Manin.relativePrime_equal_norm_iff,
    `Manin.order_ratio_of_determinant_errors,
    `Manin.phase_integral_of_branchLifts,
    `Manin.localEstimates_of_goodReduction,
    `Manin.boundaryVolumeLimit_of_products,
    `Manin.untwistedLimit_of_boundary,
    `Manin.volumeBoxBound_transport,
    `Manin.tendsto_volume_transport,
    `Manin.norm_open_count_error,
    `Manin.pairedEstimates_of_goodReduction,
    `Manin.normalizedFactor_eq_artin,
    `Manin.artin_main_term,
    `Manin.unramified_volume_of_fields,
    `Manin.tendsto_field_zero_of_purity,
    `Manin.localInputs_of_placeData,
    `Manin.volume_of_productModel,
    `Manin.adelicVolume_of_productModels,
    `Manin.volumeInputs_of_productModels,
    `Manin.uniform_deletion_tail_of_inv_sq,
    `Manin.uniform_nonintegral_mass,
    `Manin.peyre_test_integral,
    `Manin.exists_peyre_mass_of_artin,
    `Manin.productFactors_of_peyre,
    `Manin.volume_of_peyre_models,
    `Manin.additive_map_of_layer,
    `Manin.first_layer_contraction,
    `Manin.layer_commutator,
    `Manin.cofinite_localLayer,
    `Manin.cofinite_higher_contraction,
    `Manin.integrable_unitary_orbit,
    `Manin.central_phase_on_translated_average,
    `Manin.higher_slice_contraction,
    `Manin.integral_prod_weighted_slice_replace,
    `Manin.sliceProduct_bounds,
    `Manin.integral_slice_independent,
    `Manin.exists_slice_product_lt,
    `Manin.slice_vanishing,
    `Manin.exists_slice_cylinder_partition,
    `Manin.cylinderInduction_of_lower_stage,
    `Manin.layerBCH_of_expansion,
    `Manin.log_additive_mod_derived_of_expansion,
    `Manin.tendsto_mass_of_lower_stage,
    `Manin.slice_vanishing_of_lower_stage,
    `Manin.slice_orbit_independent,
    `Manin.exists_slice_operators,
    `Manin.slice_action_step,
    `Manin.slice_eval_of_action,
    `Manin.integral_sliceProduct,
    `Manin.slice_phase_limit,
    `Manin.lower_stage_of_scalar,
    `Manin.lower_stage_all_continuous,
    `Manin.averaging_of_stage_induction,
    `Manin.phase_limit_of_slices,
    `Manin.averaging_of_phase_slices,
    `Manin.slice_density_integral,
    `Manin.exists_finite_level_of_action,
    `Manin.orbit_mem_fourier_closure,
    `Manin.central_stage_span,
    `Manin.centralAction_of_chart,
    `Manin.averaging_of_centralActions,
    `Manin.contactTube_stable,
    `Manin.contactTube_height,
    `Manin.measureReal_contactTube_of_equal_parts,
    `Manin.relative_mass_contactTube,
    `Manin.split_contact_rate,
    `Manin.cond_real_tube_point_lift,
    `Manin.shell_phase_shifts,
    `Manin.shell_coset_estimate,
    `Manin.shell_two_estimates,
    `Manin.shell_tube_bounds,
    `Manin.nil_scalar_of_volume,
    `Manin.nil_mean_of_centralActions,
    `Manin.nil_box_uniform_bound,
    `Manin.nil_box_compact,
    `Manin.nil_groupWeight_variation,
    `Manin.hasCompactSupport_groupWeight,
    `Manin.nil_group_equicontinuous,
    `Manin.nil_unfold,
    `Manin.nil_uniform_of_unfold,
    `Manin.nil_uniform_groupWeight,
    `Manin.nil_box_of_volume,
    `Manin.nil_mean_and_uniform,
    `Manin.slice_divergence_of_split_contact,
    `Manin.sliceSplit_of_window_action,
    `Manin.admissible_slice_average,
    `Manin.exists_tube_labels,
    `Manin.exists_tube_operator,
    `Manin.phaseSlices_of_local,
    `Manin.sliceAt_of_tube,
    `Manin.sliceAt_empty,
    `Manin.nil_phases_of_split,
    `Manin.nil_deep_translated,
    `Manin.nil_counting_of_uniform,
    `Manin.untwistedLimit_of_lifted_coordinates,
    `Manin.isOpenPosMeasure_smul_infinitePi,
    `Manin.nil_counting_of_actions,
    `Manin.split_reciprocals_of_density,
    `Manin.groupHeight_nilShift,
    `Manin.nil_angular_fixed,
    `Manin.nilShift_window_sandwich,
    `Manin.normalizedShell_card_of_formula5,
    `Manin.nil_angular_joint_one,
    `Manin.nil_angular_uniform,
    `Manin.integral_nil_exp_weight,
    `Manin.nil_smooth_fixed,
    `Manin.nil_smooth_error,
    `Manin.nil_smooth_uniform,
    `Manin.nil_translates_of_actions,
    `Manin.nil_boundary_approx,
    `Manin.nil_uniform_of_majorants,
    `Manin.measure_nilLocalBad,
    `Manin.nil_angular_null,
    `Manin.nil_smooth_null,
    `Manin.nil_local_tests_of_actions,
    `Manin.measure_zero_mvPolynomial,
    `Manin.boundary_polynomial_charts_null,
    `Manin.chart_polynomial_of_algebraic,
    `Manin.boundary_finite_extension_charts_null,
    `Manin.orbit_eq_iff_comap,
    `Manin.orbit_eq_of_polynomial_charts,
    `Manin.peyreProbability_openProbability_eq_map,
    `Manin.nil_place_data,
    `Manin.nil_mass_of_places,
    `Manin.nil_model_of_presentation,
    `Manin.nil_mass_of_presentation,
    `Manin.nil_volume_of_presentations,
    `Manin.nilLocalTest_orbit_apply,
    `Manin.nil_distribution_of_presentations,
    `Manin.sliceLevel_of_centralGenerator,
    `Manin.orbit_mass_of_raw,
    `Manin.orbit_mass_contactTube_of_equal_parts,
    `Manin.sliceAt_of_nilTubeAt,
    `Manin.nil_reciprocals_of_prime_set,
    `Manin.nil_phase_of_tubes,
    `Manin.nil_distribution_of_split_tubes,
    `Manin.cond_tube_inverse_height,
    `Manin.map_raw_inverse_height,
    `Manin.tube_pullback_phase,
    `Manin.integrable_tube_pullback,
    `Manin.exists_tube_representation,
    `Manin.nil_operator_of_shell,
    `Manin.nil_shell_bounds,
    `Manin.nil_shell_sizes,
    `Manin.nil_shell_of_residue,
    `Manin.nil_tube_of_chart,
    `Manin.nil_split_of_residues,
    `Manin.nil_distribution_of_residues,
    `Manin.nil_error_of_listing,
    `Manin.nil_raw_mass_of_presentation,
    `Manin.nil_family_of_primes,
    `Manin.inertiaDeg_one_of_split,
    `Manin.exists_place_absNorm_of_split_extension,
    `Manin.degree_one_split,
    `Manin.nil_prime_set_of_split_count,
    `Manin.nil_distribution_of_split_primes,
    `Manin.summable_exponent_products,
    `Manin.ideal_density_zero_of_summable,
    `Manin.summable_ideals_of_primes,
    `Manin.summable_primes_of_selection,
    `Manin.eventually_split_of_place_absNorm,
    `Manin.lattice_box_count,
    `Manin.ideal_reciprocals_of_box,
    `Manin.numberField_prime_divergence,
    `Manin.galois_split_reciprocals,
    `Manin.nil_distribution_of_galois_primes,
    `Manin.exists_affine_pole,
    `Manin.bad_affine_chart_of_no_extension,
    `Manin.exists_chart_pole_of_regular_on_open,
    `Manin.proper_constants_of_point,
    `Manin.no_extension_of_identity,
    `Manin.discrete_of_normal_dim_one,
    `Manin.pole_order_all_parameters,
    `Manin.boundary_pole_of_identity,
    `Manin.boundary_component_of_dim_one,
    `Manin.pole_affine_neighborhood,
    `Manin.pole_equation_of_boundary_pole,
    `Manin.pole_component_of_identity,
    `Manin.ramificationIdx_one_of_split_extension,
    `Manin.split_descends,
    `Manin.norm_prime_unramified,
    `Manin.norm_rat_split,
    `Manin.split_quotient_equiv,
    `Manin.rational_dense_of_congruences,
    `Manin.padic_comparison,
    `Manin.completion_of_absolute_degree_one,
    `Manin.completion_of_split_extension,
    `Manin.split_integer_identification,
    `Manin.nil_local_completion,
    `Manin.exists_padic_shell_character,
    `Manin.padic_shell_toZModPow,
    `Manin.padic_last_digit,
    `Manin.exists_padic_shell_parameters,
    `Manin.exists_standard_padic_character,
    `Manin.padic_coset_toZMod,
    `Manin.padicDigitShift_mod_pow,
    `Manin.padic_shift_preserving,
    `Manin.padic_leading_coset,
    `Manin.shell_point_of_padic,
    `Manin.padic_shell_estimates,
    `Manin.padic_higher_layer,
    `Manin.nil_residue_of_padic,
    `Manin.exists_padic_estimates,
    `Manin.padic_numerator_rational,
    `Manin.padic_numerator_series,
    `Manin.padic_unit_fiber_measureReal,
    `Manin.padic_prod_shift_preserving,
    `Manin.chart_transport_subset,
    `Manin.padic_point_of_chart,
    `Manin.padic_transverse_mass,
    `Manin.padic_cell_mass,
    `Manin.padic_chart_cond_law,
    `Manin.padic_raw_cell,
    `Manin.padic_partition,
    `Manin.padic_tube_estimates,
    `Manin.nil_residue_of_raw,
    `Manin.exists_padic_haar_probability,
    `Manin.padicTransverse_map,
    `Manin.padicTransverse_mass,
    `Manin.padic_raw_of_centered,
    `Manin.padicOrderOne_preimage,
    `Manin.padic_scale_zero_fiber,
    `Manin.padic_disk_law_of_subset,
    `Manin.padicUnscale_measurable,
    `Manin.padic_scale_order_one,
    `Manin.padic_scale_product,
    `Manin.padic_scale_law,
    `Manin.padic_disk_to_chart,
    `Manin.padic_raw_of_disk,
    `Manin.padicPunctured_restrict,
    `Manin.padic_punctured_frame,
    `Manin.padic_phase_continuous,
    `Manin.padic_phase_norm,
    `Manin.padic_phase_integrable,
    `Manin.nil_residue_of_disks,
    `Manin.padic_order_one_norm,
    `Manin.padic_contact_clopen,
    `Manin.padic_contact_stable,
    `Manin.padic_contact_height,
    `Manin.padic_disk_mass,
    `Manin.padic_disk_relative,
    `Manin.padic_contact_compact,
    `Manin.padic_compact_open_tube,
    `Manin.padic_joint_limit,
    `Manin.padic_joint_quotient,
    `Manin.local_fiber_measureReal,
    `Manin.local_step_measureReal,
    `Manin.local_shell_measureReal,
    `Manin.local_contact_measureReal,
    `Manin.local_square_bijective,
    `Manin.local_square_card,
    `Manin.local_square_locallyConstant,
    `Manin.local_haar_contact,
    `Manin.local_digit_cover,
    `Manin.local_integer_compact,
    `Manin.place_compact_of_residue,
    `Manin.place_uniformizer_norm,
    `Manin.place_order_one_norm,
    `Manin.place_uniformizer_valuation,
    `Manin.place_clear_denominator,
    `Manin.place_global_surjective,
    `Manin.place_residue_card,
    `Manin.place_integer_compact,
    `Manin.place_haar_contact,
    `Manin.local_contact_map,
    `Manin.nil_local_chart_of_disks,
    `Manin.local_model_mass,
    `Manin.place_tube_measure,
    `Manin.formally_unramified_congr,
    `Manin.unramified_fiber_injective,
    `Manin.formally_smooth_step,
    `Manin.adic_successive_limit,
    `Manin.adic_compatible_algebra_lift,
    `Manin.formally_smooth_adic_lift,
    `Manin.formally_etale_residue_lift,
    `Manin.padic_unramified_eval,
    `Manin.etale_coordinates,
    `Manin.padic_translated_numerator,
    `Manin.padic_etale_lifts,
    `Manin.padic_etale_numerator,
    `Manin.continuous_of_formally_unramified,
    `Manin.etale_point_eval,
    `Manin.etale_homeomorph,
    `Manin.padic_continuous_of_unramified,
    `Manin.padic_etale_principal_part,
    `Manin.etale_center_exists,
    `Manin.etale_point_reduction_eq_iff,
    `Manin.etale_point_reduction_locallyConstant,
    `Manin.compact_principal_precomplete,
    `Manin.place_adic_complete,
    `Manin.place_etale_coordinates,
    `Manin.place_etale_frame,
    `Manin.place_etale_contact_norm,
    `Manin.etale_equation_unit_change,
    `Manin.exists_local_extension,
    `Manin.local_residue_disk_equiv_none,
    `Manin.local_disk_transport,
    `Manin.local_model_disk_of_equiv,
    `Manin.place_disk_equiv,
    `Manin.place_metric_disk,
    `Manin.exists_local_gluing,
    `Manin.local_gluing_tag,
    `Manin.local_contacts_eq,
    `Manin.local_disk_of_tag,
    `Manin.local_atlas_mass,
    `Manin.proper_section_unique,
    `Manin.proper_section_restrict,
    `Manin.local_factor_of_residue,
    `Manin.affine_section_lift,
    `Manin.affine_generic_equiv,
    `Manin.place_model_reduction_section,
    `Manin.affine_residue_lift_iff,
    `Manin.isOpen_affine_residue_fiber,
    `Manin.affine_generic_image,
    `Manin.generic_fiber_open,
    `Manin.proper_reduction_action,
    `Manin.generic_fiber_homeo,
    `Manin.proper_reduction_chart,
    `Manin.place_residue_isClopen,
    `Manin.place_model_fiber,
    `Manin.local_equation_span_at_residue,
    `Manin.local_equation_order_iff,
    `Manin.place_local_pullback,
    `Manin.model_transition_eval,
    `Manin.chart_overlap,
    `Manin.model_contact_ideal,
    `Manin.scheme_contact_stable,
    `Manin.divisor_chart_iff,
    `Manin.scheme_contact_in_chart,
    `Manin.stratum_coverage,
    `Manin.stratum_contacts,
    `Manin.stratum_contact_mass,
    `Manin.finite_scalarPoint_affine,
    `Manin.finite_scalarPoint,
    `Manin.place_stratum_cell,
    `Manin.place_scheme_contact_mass,
    `Manin.model_height,
    `Manin.scheme_contact_height,
    `Manin.divisor_ideal_transition,
    `Manin.divisor_action_ideal,
    `Manin.model_chart_density,
    `Manin.proper_atlas_mass,
    `Manin.narrowRel_refl,
    `Manin.narrowRel_symm,
    `Manin.narrowRel_iff_normalized,
    `Manin.narrowRel_trans,
    `Manin.narrowRel_mul,
    `Manin.narrowClass_eq_iff,
    `Manin.narrowClass_surjective,
    `Manin.narrowClass_multiplicative,
    `Manin.narrowClass_finite,
    `Manin.narrow_residue_limit,
    `Manin.narrow_estimate,
    `Manin.narrow_field_input,
    `Manin.narrow_field_count,
    `Manin.narrow_character_mean,
    `Manin.narrow_deleted_series,
    `Manin.narrowClass_eq_iff_fraction,
    `Manin.narrowPrincipal_local,
    `Manin.narrowLocal_principal,
    `Manin.narrowClass_eq_iff_local,
    `Manin.narrowFraction_eq_iff,
    `Manin.narrowFraction_representative,
    `Manin.narrow_window,
    `Manin.narrowFraction_denominator,
    `Manin.narrowFraction_integral,
    `Manin.narrow_uniformizer_exists,
    `Manin.narrow_descent,
    `Manin.narrow_idele_mean,
    `Manin.narrowLocalUnits_of_dvd,
    `Manin.narrow_conductor_limits,
    `Manin.narrowSingleAdele_mul,
    `Manin.narrow_infinite_trivial,
    `Manin.narrow_adic_tendsto,
    `Manin.narrow_idele_tendsto,
    `Manin.narrow_conductor_exists,
    `Manin.narrow_finite_descent,
    `Manin.narrow_finite_limits,
    `Manin.narrowOne_split,
    `Manin.narrowOne_class_eq,
    `Manin.narrowOne_residue_limit,
    `Manin.narrowOne_residue,
    `Manin.narrowOne_pullback,
    `Manin.narrowOne_character_mean,
    `Manin.narrowOne_finite_limits,
    `Manin.narrow_finite_limits_all,
    `Manin.ray_aligned_unit,
    `Manin.ray_aligned_one,
    `Manin.ray_aligned_mul,
    `Manin.ray_aligned_inv,
    `Manin.ray_local_units_iff,
    `Manin.ray_real_place,
    `Manin.ray_diagonal_iff,
    `Manin.ray_unit_closure,
    `Manin.ray_kernel_iff,
    `Manin.ray_uniformizer_aligned,
    `Manin.ray_uniformizer_count,
    `Manin.ray_aligned_surjective,
    `Manin.ray_milne_comparison,
    `Manin.grs_totient_eq,
    `Manin.grs_narrow_input,
    `Manin.ray_literature_limits,
    `Manin.narrowIdealWeight_multiplicative,
    `Manin.narrowIdealWeight_prime,
    `Manin.norm_narrowIdealWeight,
    `Manin.eulerCoordinate_narrowIdealWeight,
    `Manin.validRow_narrowIdealWeight,
    `Manin.narrow_finite_valid_row,
    `Manin.finite_weight_same_prime,
    `Manin.finite_row_modulus,
    `Manin.finite_character_row,
    `Manin.finite_twist_bounds,
    `Manin.validRow_finite_twist,
    `Manin.finite_volume_of_fields_zero,
    `Manin.finite_uniformizer_independent,
    `Manin.finite_weight_uniformizer,
    `Manin.finite_field_count_input,
    `Manin.finite_volume_of_narrow_zero,
    `Manin.unitaryArch_finite,
    `Manin.unitaryArchNorm_mul,
    `Manin.unitaryArchNorm_pos,
    `Manin.unitaryArchNorm_arch,
    `Manin.unitaryFiniteNorm_pos,
    `Manin.unitaryFiniteNorm_mul,
    `Manin.unitaryFiniteNorm_one,
    `Manin.unitaryFiniteNorm_uniformizer,
    `Manin.unitaryFiniteNorm_principal,
    `Manin.unitaryIdealIdele_multiplicative,
    `Manin.unitaryIdealIdele_prime,
    `Manin.unitary_weight,
    `Manin.unitary_weight_multiplicative,
    `Manin.unitary_weight_norm,
    `Manin.unitary_weight_prime,
    `Manin.unitary_weight_conj,
    `Manin.unitaryNorm_pos,
    `Manin.unitaryNorm_mul,
    `Manin.unitaryNorm_arch,
    `Manin.unitaryNorm_principal,
    `Manin.unitaryNorm_uniformizer,
    `Manin.unitaryNorm_ideal,
    `Manin.unitary_conj_character,
    `Manin.unitary_tate_term,
    `Manin.unitary_tate_comparison,
    `Manin.unitary_cancellation_of_tate,
    `Manin.unitary_cancellation,
    `Manin.unitary_omitted_limits,
    `Manin.unitary_twist_bounds,
    `Manin.unitary_twist_input,
    `Manin.unitary_valid_row,
    `Manin.unitaryFullZeta_of_ordinary,
    `Manin.unitary_delete,
    `Manin.unitary_pole_mul,
    `Manin.unitaryExtra_mem,
    `Manin.unitaryRestrict_sum,
    `Manin.unitary_one_nested,
    `Manin.unitary_norm_term_mul,
    `Manin.unitaryZetaFactor_diff,
    `Manin.unitaryZetaFactor_residue,
    `Manin.unitary_zeta_delete,
    `Manin.unitary_deleted_zeta,
    `Manin.unitaryZetaFactor_one,
    `Manin.unitaryZetaFactor_pow,
    `Manin.unitary_omitted_full,
    `Manin.unitaryRestrict_val,
    `Manin.fullZetaScaled_of_hasSum,
    `Manin.ordinary_zeta_residue_limit,
    `Manin.ordinary_zeta_residue,
    `Manin.unitary_valid_row_full,
    `Manin.unitaryFiniteNorm_continuous,
    `Manin.unitaryArchNorm_continuous,
    `Manin.unitaryArch_continuous,
    `Manin.unitaryNorm_continuous,
    `Manin.unitaryClassNorm_mk,
    `Manin.unitaryClassNorm_pos,
    `Manin.unitaryClassNorm_continuous,
    `Manin.unitaryClass_character,
    `Manin.unitary_reflect_diff,
    `Manin.unitary_reflect_term,
    `Manin.unitary_reflect_tate,
    `Manin.unitary_single_cancellation,
    `Manin.unitary_omitted_single,
    `Manin.unitary_twist_single,
    `Manin.unitary_row_single,
    `Manin.unitary_nested_unramified,
    `Manin.unitary_nested_weight,
    `Manin.unitaryEuler_diff,
    `Manin.unitaryEuler_ne,
    `Manin.unitary_series_sum,
    `Manin.unitary_series_delete,
    `Manin.unitary_series_restore,
    `Manin.unitary_tate_iff_on,
    `Manin.unitary_comparison_delete,
    `Manin.unitary_comparison_restore,
    `Manin.unitary_nested_tate_iff,
    `Manin.unitary_restored_cancellation,
    `Manin.unitary_twist_restored,
    `Manin.unitary_row_restored,
    `Manin.unitary_small_powers,
    `Manin.unitaryLocal_same,
    `Manin.unitaryLocal_ne,
    `Manin.unitaryLocal_continuous,
    `Manin.unitaryLocal_conductor,
    `Manin.unitary_real_phase,
    `Manin.unitary_complex_phase,
    `Manin.unitaryGaussian_continuous,
    `Manin.unitaryGaussian_one_ne,
    `Manin.unitary_test_unit,
    `Manin.unitary_test_away,
    `Manin.unitary_test_conductor,
    `Manin.unitary_test_support,
    `Manin.unitary_test_outside,
    `Manin.unitary_test_one,
    `Manin.unitary_local_prime,
    `Manin.unitary_test_locally_constant,
    `Manin.unitary_test_compact,
    `Manin.valuation_integer_compact,
    `Manin.valuation_test_compact,
    `Manin.valuation_finite_integer_compact,
    `Manin.valuation_finite_test_compact,
    `Manin.valuation_restricted_finprod,
    `Manin.valuation_finite_test_locally_constant,
    `Manin.valuation_finite_bruhat,
    `Manin.arch_local_data,
    `Manin.unitary_euler_product,
    `Manin.unitaryGamma_diff,
    `Manin.unitaryGamma_ne,
    `Manin.unitary_mellin,
    `Manin.unitary_shell_sum,
    `Manin.unitary_shell_product,
    `Manin.unitary_ready,
    `Manin.unitary_global_tate,
    `Manin.unitary_lemma_8_1_aux,
    `Manin.unitary_lemma_8_1,
    `Manin.unitary_tail_units,
    `Manin.unitary_finite_ramification,
    `Manin.global_twist_input,
    `Manin.global_unitary_row,
    `Manin.unitaryBelow_dvd,
    `Manin.unitary_modulus_mono,
    `Manin.unitary_common_empty,
    `Manin.unitary_common_support,
    `Manin.unitary_common_cover,
    `Manin.pole_count_deleted,
    `Manin.pole_count,
    `Manin.pole_ordinary_row,
    `Manin.characterTwist_trivial,
    `Manin.character_row,
    `Manin.common_character_rows,
    `Manin.character_volume_zero,
    `Manin.local_disk_volume,
    `Manin.local_atlas_fiber_volume,
    `Manin.local_atlas_volume,
    `Manin.local_atlas_fiber_measure,
    `Manin.local_atlas_measure,
    `Manin.local_atlas_finite,
    `Manin.smooth_fiber_density,
    `Manin.proper_model_volume,
    `Manin.field_point_factor_iff,
    `Manin.scalar_subscheme_card,
    `Manin.scalar_complement_card,
    `Manin.scalar_open_closed_card,
    `Manin.scalar_open_estimate,
    `Manin.scalar_affine_card,
    `Manin.scalar_affine_card_of_iso,
    `Manin.affine_volume_estimate,
    `Manin.scalar_orbit_estimate,
    `Manin.proper_orbit_volume,
    `Manin.finite_mass_of_error,
    `Manin.split_model_estimate,
    `Manin.scalar_iso_card,
    `Manin.split_point_estimate,
    `Manin.disk_shift,
    `Manin.disk_product_measurable_add,
    `Manin.local_disk_shift,
    `Manin.local_disk_shift_of_formula,
    `Manin.chart_center_shift,
    `Manin.chart_center_transport,
    `Manin.etale_disk_coordinates_eq,
    `Manin.etale_chart_center,
    `Manin.etale_chart_pushforward,
    `Manin.metric_at_center,
    `Manin.smooth_chart_of_center,
    `Manin.adapted_chart_of_center,
    `Manin.scalar_point_map_injective,
    `Manin.model_factors_iff_mem_scalar_range,
    `Manin.proper_reduction_map,
    `Manin.model_factors_proper_reduction,
    `Manin.scheme_contact_subset_range,
    `Manin.scheme_contact_image_preimage,
    `Manin.map_cond_on_image,
    `Manin.scheme_contact_cond,
    `Manin.unitary_trivial_windows,
    `Manin.unitary_enlarged_windows,
    `Manin.unitary_family_windows,
    `Manin.unitary_family_global,
    `Manin.unitary_half_gaussian,
    `Manin.unitary_real_mellin,
    `Manin.unitary_real_integral,
    `Manin.unitary_real_integrable,
    `Manin.unitary_complex_mellin,
    `Manin.unitary_complex_integral,
    `Manin.unitary_complex_integrable,
    `Manin.unitary_mellin_all,
    `Manin.unitary_arch_integral,
    `Manin.unitary_frequency,
    `Manin.unitary_real_parameter,
    `Manin.unitary_complex_parameter,
    `Manin.unitary_matches_exists,
    `Manin.unitary_simultaneous,
    `Manin.mellin_volume_zero,
    `Manin.homeo_of_same_image,
    `Manin.puncture_homeo,
    `Manin.restrict_disk_comap,
    `Manin.puncture_measure,
    `Manin.padic_disk_of_intrinsic,
    `Manin.padic_disk_on_orbit,
    `Manin.padic_etale_fiber,
    `Manin.padic_open_integer,
    `Manin.padic_model_residue,
    `Manin.padic_model_fiber,
    `Manin.orbit_iff_not_model_factors,
    `Manin.orbit_puncture,
    `Manin.orbit_puncture_in_chart,
    `Manin.padic_model_normal,
    `Manin.padic_model_order,
    `Manin.padic_scheme_order,
    `Manin.padic_scheme_orbit,
    `Manin.padic_orbit_witness,
    `Manin.padic_orbit_principal_part,
    `Manin.padic_stratum_disjoint,
    `Manin.padic_stratum_contacts,
    `Manin.padic_scheme_disk,
    `Manin.padic_stratum_estimates,
    `Manin.padic_tangent_measure_map,
    `Manin.padic_tangent_map,
    `Manin.padic_full_disk_law,
    `Manin.unitaryFiniteBorelSpace,
    `Manin.unitaryStratum_zero,
    `Manin.unitaryStratum_disjoint,
    `Manin.unitaryStratum_union,
    `Manin.unitaryStratum_measurable,
    `Manin.unitary_uniformizer_exists,
    `Manin.unitaryStratum_image,
    `Manin.unitary_finite_haar,
    `Manin.unitary_local_norm_one,
    `Manin.unitary_omitted_integral,
    `Manin.unitary_local_ratio,
    `Manin.unitary_away_integral,
    `Manin.unitary_gaussian_schwartz,
    `Manin.unitary_schwartz_mul_pow,
    `Manin.unitary_real_schwartz,
    `Manin.unitary_complex_schwartz,
    `Manin.unitary_tensor_schwartz,
    `Manin.unitary_gaussian_tensor,
    `Manin.unitary_real_box,
    `Manin.unitary_complex_box,
    `Manin.unitaryCylinder_measurable,
    `Manin.unitaryCylinder_eventually,
    `Manin.unitary_exhaust,
    `Manin.unitary_compact_tail,
    `Manin.unitary_box_mass,
    `Manin.unitary_local_L1,
    `Manin.unitary_transport_factorization,
    `Manin.unitary_schwartz_continuation,
    `Manin.unitary_simultaneous_of_transport,
    `Manin.cylinder_volume_zero,
    `Manin.biquad_square_hensel,
    `Manin.biquad_zero_residue,
    `Manin.biquad_square_lift,
    `Manin.biquad_square_reduce,
    `Manin.biquad_valuation_one_nonsquare,
    `Manin.biquad_square_units,
    `Manin.biquad_three_unit,
    `Manin.biquad_three_valuations,
    `Manin.biquad_three_obstruction,
    `Manin.biquad_thirteen_residue,
    `Manin.biquad_seventeen_residue,
    `Manin.biquad_square_at_thirteen,
    `Manin.biquad_square_at_seventeen,
    `Manin.biquad_square_at_two,
    `Manin.biquad_local_square,
    `Manin.biquad_real_squares,
    `Manin.biquad_root_integral,
    `Manin.biquad_root_minpoly,
    `Manin.biquad_simple_two,
    `Manin.biquad_simple_one,
    `Manin.biquad_simple_bounds,
    `Manin.biquad_affine_basis,
    `Manin.biquad_affine_square,
    `Manin.biquad_nonsquare_adjoin,
    `Manin.biquad_degree_tower,
    `Manin.biquad_degree_four,
    `Manin.biquad_square_adjoin_of_product,
    `Manin.biquad_degree_le_two,
    `Manin.biquad_degree_positive,
    `Manin.biquad_simple_normal,
    `Manin.biquad_galois,
    `Manin.biquad_aut_card,
    `Manin.biquad_distinct_primes_degree,
    `Manin.biquad_global_first,
    `Manin.biquad_global_second,
    `Manin.biquad_three_degree,
    `Manin.biquad_finite_degree,
    `Manin.biquad_real_degree,
    `Manin.biquad_decomposition_card,
    `Manin.biquad_three_decomposition,
    `Manin.biquad_finite_decomposition,
    `Manin.biquad_real_decomposition,
    `Manin.biquad_cocycle_left,
    `Manin.biquad_cocycle_right,
    `Manin.biquad_cocycle_double,
    `Manin.biquad_cocycle_split,
    `Manin.biquad_cross_add,
    `Manin.biquad_cross_cocycle,
    `Manin.biquad_cocycle_classes,
    `Manin.biquad_sign_cases,
    `Manin.biquad_sign_add,
    `Manin.biquad_sign_injective,
    `Manin.biquad_signs_injective,
    `Manin.biquad_sign_equiv,
    `Manin.biquad_restrict_sign,
    `Manin.biquad_image_mem,
    `Manin.biquad_image_card,
    `Manin.biquad_image_top_iff,
    `Manin.biquad_three_image,
    `Manin.biquad_finite_image,
    `Manin.biquad_real_image,
    `Manin.biquad_shift_iff,
    `Manin.biquad_shift_classes,
    `Manin.biquad_half,
    `Manin.biquad_circle_two,
    `Manin.biquad_normalize_eq_iff,
    `Manin.biquad_normalize_invariant,
    `Manin.biquad_hom_double,
    `Manin.biquad_invariant_card,
    `Manin.biquad_invariant_four,
    `Manin.biquad_invariant_zero,
    `Manin.biquad_detect_iff,
    `Manin.biquad_detect_surjective,
    `Manin.biquad_classes_two,
    `Manin.biquad_pair_primitive,
    `Manin.biquad_cyclic_split,
    `Manin.biquad_proper_split,
    `Manin.biquad_kernel_of_full,
    `Manin.biquad_kernel_of_proper,
    `Manin.biquad_kernel_card,
    `Manin.example_cocycle_kernel,
    `Manin.biquad_inflation_fiber,
    `Manin.biquad_inflation_descend,
    `Manin.biquad_inflation_normalized,
    `Manin.biquad_inflation_injective,
    `Manin.biquad_permutation_iff,
    `Manin.biquad_permutation_split,
    `Manin.biquad_circle_lift,
    `Manin.biquad_integral_iff,
    `Manin.biquad_average_spec,
    `Manin.biquad_rational_average,
    `Manin.biquad_rational_unique,
    `Manin.biquad_primitive_spec,
    `Manin.biquad_h_one_iff,
    `Manin.biquad_h_one_surjective,
    `Manin.biquad_h_one_four,
    `Manin.biquad_delta_two,
    `Manin.biquad_delta_sub,
    `Manin.biquad_delta_principal,
    `Manin.biquad_two_of_cast,
    `Manin.biquad_two_average_zero,
    `Manin.biquad_two_average_normal,
    `Manin.biquad_two_average,
    `Manin.biquad_delta_cast,
    `Manin.biquad_delta_reduce,
    `Manin.biquad_shift_delta_iff,
    `Manin.biquad_two_reduction,
    `Manin.biquad_two_lift,
    `Manin.biquad_two_boundary_of_principal,
    `Manin.biquad_two_principal_of_boundary,
    `Manin.biquad_h_two_test,
    `Manin.biquad_h_two_iff,
    `Manin.biquad_h_two_surjective,
    `Manin.biquad_h_two_classes,
    `Manin.biquad_h_two_apply,
    `Manin.biquad_h_two_two,
    `Manin.biquad_h_two_restrict,
    `Manin.biquad_h_two_local_iff,
    `Manin.biquad_h_two_kernel_iff,
    `Manin.biquad_h_two_kernel_card,
    `Manin.biquad_local_split_iff,
    `Manin.biquad_localization_iff,
    `Manin.biquad_radical_sq,
    `Manin.biquad_places_first,
    `Manin.biquad_places_second,
    `Manin.biquad_arithmetic_kernels,
    `Manin.unitaryInfinityIn_continuous,
    `Manin.unitaryInfinityOut_real,
    `Manin.unitaryInfinityOut_complex,
    `Manin.unitaryInfinityOut_continuous,
    `Manin.unitaryInfinityIn_finite,
    `Manin.unitaryInfinityIn_mixed,
    `Manin.unitaryInfinityOut_in,
    `Manin.unitaryInfinityIn_out,
    `Manin.unitaryAt_continuous,
    `Manin.unitaryPlace_injective,
    `Manin.unitaryPack_continuous,
    `Manin.unitaryAt_pack,
    `Manin.unitaryAt_outside,
    `Manin.unitaryPack_single,
    `Manin.unitaryPack_infinite,
    `Manin.unitarySelected_mem,
    `Manin.unitarySelected_away,
    `Manin.unitaryKernel_compact,
    `Manin.unitaryCylinder_open,
    `Manin.unitaryFront_continuous,
    `Manin.unitaryRead_continuous,
    `Manin.unitaryFront_arch,
    `Manin.unitaryFront_left,
    `Manin.unitaryFront_right,
    `Manin.unitaryFront_other,
    `Manin.unitaryFront_read,
    `Manin.unitaryJoin_continuous,
    `Manin.unitaryJoin_arch,
    `Manin.unitaryJoin_selected,
    `Manin.unitaryJoin_other,
    `Manin.unitaryRead_join,
    `Manin.unitaryBox_subset,
    `Manin.unitaryJoin_left,
    `Manin.unitaryJoin_right,
    `Manin.unitaryJoin_box,
    `Manin.unitaryJoin_omitted,
    `Manin.unitaryJoin_additional,
    `Manin.unitaryJoin_infinity,
    `Manin.unitary_cylinder_coordinates,
    `Manin.unitaryAdic_countable,
    `Manin.unitaryFinite_countable,
    `Manin.unitaryIdele_countable,
    `Manin.unitary_real_scaling,
    `Manin.unitary_complex_scaling,
    `Manin.unitaryLift_val,
    `Manin.unitaryLift_ne,
    `Manin.unitaryLift_measurable,
    `Manin.unitaryRealBorel,
    `Manin.unitaryComplexBorel,
    `Manin.unitary_real_sigma,
    `Manin.unitary_real_transport,
    `Manin.unitary_real_integrable_iff,
    `Manin.unitary_real_left,
    `Manin.unitary_real_mass,
    `Manin.unitary_complex_sigma,
    `Manin.unitary_complex_transport,
    `Manin.unitary_complex_integrable_iff,
    `Manin.unitary_complex_left,
    `Manin.unitary_complex_mass,
    `Manin.unitary_restrict_sigmaFinite,
    `Manin.unitary_compare_haar,
    `Manin.unitaryIdeleBorelSpace,
    `Manin.unitary_local_compact,
    `Manin.unitary_tail_probability,
    `Manin.unitary_block_mass,
    `Manin.unitary_product_mass,
    `Manin.unitary_product_invariant,
    `Manin.unitary_product_sigma,
    `Manin.unitary_cylinder_measure,
    `Manin.unitaryTailBorel,
    `Manin.unitary_real_countable,
    `Manin.unitary_complex_countable,
    `Manin.unitary_tail_countable,
    `Manin.torus_inverse_factor,
    `Manin.torus_order_formulas,
    `Manin.unitaryJoin_factors,
    `Manin.unitaryInfinity_factors,
    `Manin.unitary_real_fubini,
    `Manin.unitary_complex_fubini,
    `Manin.unitary_infinite_fubini,
    `Manin.unitary_block_fubini,
    `Manin.unitary_cylinder_transport,
    `Manin.unitary_factorization_of_full_zeta,
    `Manin.unitary_infinite_L1,
    `Manin.unitary_block_L1,
    `Manin.tensor_volume_zero,
    `Manin.unitary_simultaneous_of_continuation,
    `Manin.tensor_windows,
    `Manin.unitaryBox_compact_interior,
    `Manin.unitaryIdele_locallyCompact,
    `Manin.unitaryBox_mass,
    `Manin.unitaryHaar_exists_unique,
    `Manin.unitaryHaar_cylinders,
    `Manin.unitary_test_at_zero,
    `Manin.unitary_pure_test,
    `Manin.tensor_haar,
    `Manin.tensor_data,
    `Manin.torus_degree_log,
    `Manin.torus_degree_log_prod,
    `Manin.torus_degree_coordinate,
    `Manin.torusSplit_fst,
    `Manin.torusSplit_snd,
    `Manin.torusSplit_symm,
    `Manin.torusSplit_kernel,
    `Manin.torusSplit_section,
    `Manin.torusExtend_continuous,
    `Manin.torusExtend_apply,
    `Manin.torusExtend_kernel,
    `Manin.torusExtend_section,
    `Manin.torusExtend_unique,
    `Manin.torusExtend_ne_one,
    `Manin.torusExtend_on_diagonal,
    `Manin.torus_norm_sigma,
    `Manin.torus_norm_interval,
    `Manin.torus_neg_log,
    `Manin.torus_neg_log_pi,
    `Manin.torus_log_marginal,
    `Manin.torus_product_marginal,
    `Manin.torus_quotient_scale,
    `Manin.torus_marginal_mass,
    `Manin.torus_norm_mass,
    `Manin.torus_kernel_compact,
    `Manin.torus_trace_invariant,
    `Manin.torus_trace_fixed,
    `Manin.torus_trace_pair_invariant,
    `Manin.torus_trace_pair_basis,
    `Manin.torus_trace_scale_apply,
    `Manin.torus_trace_right_inverse,
    `Manin.torusSection_apply,
    `Manin.torus_log_cocharacters,
    `Manin.torusSection_log,
    `Manin.torus_range_eq_kernel,
    `Manin.torusDetect_apply,
    `Manin.torus_detect_lift,
    `Manin.torusDetect_surjective,
    `Manin.torusDetect_kernel_card,
    `Manin.torus_character_multiplicity,
    `Manin.torus_brauer_extension,
    `Manin.torus_brauer_sum,
    `Manin.torusEvaluation_apply,
    `Manin.torusEvaluation_surjective,
    `Manin.torusEvaluation_kernel_card,
    `Manin.torusEvaluation_sum,
    `Manin.torus_trace_expansion,
    `Manin.torus_trace_dual_expansion,
    `Manin.torus_diagonal_value,
    `Manin.torus_diagonal_mem_range,
    `Manin.torus_diagonal_character,
    `Manin.torusPullback_apply,
    `Manin.torusPullback_mem_ker,
    `Manin.torusPullback_pow,
    `Manin.torusPullback_killed,
    `Manin.torusPullback_section,
    `Manin.torusRestrict_apply,
    `Manin.torusAddExtend_apply,
    `Manin.torusRestrict_extend,
    `Manin.torusExtend_restrict_pullback,
    `Manin.torusPullbackKernelEquiv_apply,
    `Manin.torusPullbackKernelEquiv_symm,
    `Manin.torus_lattice_retract,
    `Manin.torusRetractSum_equivariant,
    `Manin.torus_lattice_power,
    `Manin.torusBoundaryMap_apply,
    `Manin.torusBoundaryCharacter_apply,
    `Manin.torusBoundaryCharacter_diagonal,
    `Manin.torusBoundary_prod,
    `Manin.torusBoundary_mem_ker,
    `Manin.torusBoundary_mem_ker_iff,
    `Manin.torus_evaluation_criterion,
    `Manin.torus_brauer_criterion,
    `Manin.torus_orbit_invariant,
    `Manin.torus_orbit_exp,
    `Manin.torus_boundary_orbit_character,
    `Manin.torus_boundary_orbit_exp,
    `Manin.torusPrDual_apply,
    `Manin.torusPrCoords_apply,
    `Manin.torusPr_fst,
    `Manin.torusPr_snd,
    `Manin.torusPr_symm_apply,
    `Manin.torusPr_reconstruct,
    `Manin.torusPr_ker,
    `Manin.torusPr_ker_reconstruct,
    `Manin.torus_index_finite,
    `Manin.torus_index_pos,
    `Manin.torus_index_dual_injective,
    `Manin.torus_index_natAbs,
    `Manin.torus_index_det,
    `Manin.torus_index_transpose,
    `Manin.torus_index_dual_matrix,
    `Manin.torus_index_dual,
    `Manin.torus_matrix_measure,
    `Manin.torus_unimodular_split,
    `Manin.torus_picard_volume,
    `Manin.torus_jacobian,
    `Manin.torus_dual_matrix_apply,
    `Manin.torus_dual_unimodular,
    `Manin.torus_coordinate_split,
    `Manin.torus_coordinate_jacobian,
    `Manin.torus_character_orthogonal,
    `Manin.torus_orthogonal_integrable,
    `Manin.torus_orthogonal_integral,
    `Manin.torus_orthogonal,
    `Manin.tate_tensor_continuation,
    `Manin.unitary_class_module,
    `Manin.unitary_class_line,
    `Manin.unitary_specialize_tate,
    `Manin.tate_volume_zero,
    `Manin.tate_windows,
    `Manin.unitary_full_group,
    `Manin.unitary_voight_residue,
    `Manin.unitary_voight_apply,
    `Manin.unitary_kato_apply,
    `Manin.unitary_simultaneous_of_literature,
    `Manin.literature_volume_zero,
    `Manin.literature_windows,
    `Manin.biquad_boundary_average,
    `Manin.biquad_boundary_lift,
    `Manin.biquad_boundary_cyclic,
    `Manin.biquad_boundary_even,
    `Manin.biquad_boundary_split,
    `Manin.biquad_boundary_hyperplane,
    `Manin.biquad_action_zero,
    `Manin.biquad_action_add,
    `Manin.biquad_picard_fiber,
    `Manin.biquad_pull_bijective,
    `Manin.biquad_picard_normal,
    `Manin.biquad_picard_lift,
    `Manin.biquad_picard_preimage,
    `Manin.biquad_picard_exact,
    `Manin.biquad_picard_iff,
    `Manin.biquad_picard_two_spec,
    `Manin.biquad_picard_connect_apply,
    `Manin.biquad_picard_bijective,
    `Manin.biquad_picard_apply,
    `Manin.biquad_picard_two,
    `Manin.biquad_index_lift,
    `Manin.biquad_index_descend,
    `Manin.biquad_index_lift_iff,
    `Manin.biquad_connecting_iff,
    `Manin.biquad_connecting_surjective,
    `Manin.biquad_index,
    `Manin.biquad_orbit_fixed,
    `Manin.biquad_orbit_expansion,
    `Manin.biquad_orbit_image,
    `Manin.biquad_orbit_index,
    `Manin.biquad_continuous_difference,
    `Manin.biquad_continuous_compare,
    `Manin.biquad_continuous_split,
    `Manin.biquad_inflated_respects,
    `Manin.biquad_inflation_mem,
    `Manin.biquad_inflation_inj,
    `Manin.biquad_inflation_range,
    `Manin.biquad_global_equiv_apply,
    `Manin.biquad_global_kernel_two,
    `Manin.biquad_restriction_zero,
    `Manin.biquad_restriction_iff,
    `Manin.biquad_vanishing_iff,
    `Manin.biquad_vanishing_card,
    `Manin.biquad_embedding_continuous,
    `Manin.biquad_embedding_restrict,
    `Manin.biquad_embedding_sign,
    `Manin.biquad_local_restriction,
    `Manin.biquadCompletionCharZero,
    `Manin.biquad_place_continuous,
    `Manin.biquad_place_embedding,
    `Manin.biquad_place_image,
    `Manin.biquad_rational_surjective,
    `Manin.biquad_rational_rows,
    `Manin.biquad_global_rows,
    `Manin.biquad_evaluation_order,
    `Manin.biquad_detection,
    `Manin.biquad_table,
    `Manin.biquad_brauer_all,
    `Manin.biquad_brauer_proper,
    `Manin.biquad_on_orbit_fixed,
    `Manin.biquad_orbit_map_zero,
    `Manin.biquad_orbit_map_injective,
    `Manin.biquad_orbit_map_range,
    `Manin.biquad_orbit_map_index,
    `Manin.biquad_orbit_map_basis,
    `Manin.biquad_orbit_volume,
    `Manin.biquad_split_preserving,
    `Manin.biquad_boundary_volume,
    `Manin.biquad_simplex_slice,
    `Manin.biquad_simplex_integral,
    `Manin.biquad_simplex_volume,
    `Manin.biquad_simplex,
    `Manin.biquad_slice_chart_map,
    `Manin.biquad_slice_anticanonical,
    `Manin.biquad_slice_dual,
    `Manin.biquad_slice_directions,
    `Manin.biquad_alpha_index,
    `Manin.biquad_alpha,
    `Manin.biquad_alpha_of_sequence,
    `Manin.biquad_infinity_differential,
    `Manin.biquad_infinity_kaehler,
    `Manin.biquad_infinity_det,
    `Manin.biquad_infinity_jacobian,
    `Manin.biquad_infinity_pole,
    `Manin.biquad_infinity_valuation,
    `Manin.biquad_toric_log_product,
    `Manin.biquad_toric_log_power,
    `Manin.biquad_toric_change,
    `Manin.biquad_toric_chart,
    `Manin.biquad_toric_pole,
    `Manin.biquad_toric_parameter,
    `Manin.biquad_pairing_order,
    `Manin.biquad_group_two,
    `Manin.biquad_not_dense,
    `Manin.biquad_conclusion,
    `Manin.unitary_exceptional_decay,
    `Manin.unitary_cheb_decay,
    `Manin.unitary_scale_top,
    `Manin.unitary_li_bound,
    `Manin.unitary_li_linear,
    `Manin.unitary_identity_primes,
    `Manin.unitary_degree_one_primes,
    `Manin.unitary_identity_density,
    `Manin.unitary_split_estimate,
    `Manin.unitary_exclude_estimate,
    `Manin.split_normalization,
    `Manin.split_count_nat,
    `Manin.nil_chebotarev_apply,
    `Manin.unitary_mem_below,
    `Manin.unitary_mem_window,
    `Manin.unitary_below_mono,
    `Manin.unitary_boundary,
    `Manin.unitary_below_estimate,
    `Manin.unitary_window_ratio,
    `Manin.unitary_split_window_ratio,
    `Manin.unitary_count_div_top,
    `Manin.unitary_error_limit,
    `Manin.unitary_reciprocal_limit,
    `Manin.unitary_window_mass,
    `Manin.unitary_split_window_mass,
    `Manin.unitary_mem_dyadic,
    `Manin.unitary_dyadic_subset,
    `Manin.unitary_dyadic_inner,
    `Manin.unitary_dyadic_mass,
    `Manin.unitary_centers,
    `Manin.unitary_gamma_pos,
    `Manin.unitary_last_block,
    `Manin.unitary_block_bounds,
    `Manin.unitary_block_gap,
    `Manin.unitary_block_slots,
    `Manin.unitary_block_decay,
    `Manin.unitary_round_reciprocal_bound,
    `Manin.unitary_round_reciprocal,
    `Manin.unitary_round_exp,
    `Manin.unitary_round_log_loss,
    `Manin.unitary_round_log_loss_small,
    `Manin.unitary_slot_bounds,
    `Manin.unitary_slot_scale,
    `Manin.unitary_slot_gap,
    `Manin.unitary_slot_disjoint,
    `Manin.unitary_labeled_slots,
    `Manin.unitary_slot_power,
    `Manin.unitary_last_scale,
    `Manin.unitary_slot_mass,
    `Manin.unitary_slot_uniform,
    `Manin.unitary_split_slot_size,
    `Manin.unitary_interval_lower,
    `Manin.unitary_twice_uniform,
    `Manin.unitary_marked_windows,
    `Manin.unitary_cost,
    `Manin.unitary_depth_floor,
    `Manin.unitary_slot_loss,
    `Manin.unitary_slot_base,
    `Manin.unitary_split_fiber,
    `Manin.unitary_fiber_below,
    `Manin.unitary_rational_norm,
    `Manin.unitary_base_choice,
    `Manin.unitary_artin_class,
    `Manin.unitary_distinguished,
    `Manin.unitary_marking_primes,
    `Manin.unitaryRayDensity_pos,
    `Manin.unitary_ray_estimate,
    `Manin.unitary_ray_prefix,
    `Manin.unitary_ray_uniform,
    `Manin.unitary_ray_linear,
    `Manin.unitary_ray_class_linear,
    `Manin.unitary_mem_ray_box,
    `Manin.unitary_ray_multiply_mem,
    `Manin.unitary_ray_division,
    `Manin.unitary_ray_division_card,
    `Manin.unitary_mem_above,
    `Manin.unitary_above_card,
    `Manin.unitary_local_zeta_inv,
    `Manin.unitary_local_zeta_pos,
    `Manin.unitary_ray_residue,
    `Manin.unitary_interval_subset,
    `Manin.unitary_ray_interval,
    `Manin.unitary_interval_uniform,
    `Manin.unitary_example_diag,
    `Manin.unitary_example_bracket,
    `Manin.unitary_example_bracket_trace,
    `Manin.unitary_example_bracket_range,
    `Manin.unitary_example_exp,
    `Manin.unitary_example_bch,
    `Manin.unitary_example_adjoint,
    `Manin.unitary_example_coordinates,
    `Manin.unitary_example_exp_conjugate,
    `Manin.unitary_example_exp_inverse,
    `Manin.unitary_example_exp_commutator,
    `Manin.unitary_example_exact,
    `Manin.unitary_example_injective,
    `Manin.unitary_example_rightInverse,
    `Manin.unitary_example_surjective,
    `Manin.unitary_example_conjugate,
    `Manin.unitary_example_fixed,
    `Manin.unitary_example_invariant_maps,
    `Manin.unitary_example_coboundary,
    `Manin.unitary_example_dual_kernel,
    `Manin.unitary_example_dual_pair,
    `Manin.unitary_example_weights,
    `Manin.unitary_example_class,
    `Manin.unitary_example_cocycle,
    `Manin.unitary_example_beta,
    `Manin.unitary_example_preserving,
    `Manin.unitary_example_anticanonical,
    `Manin.unitary_example_dual_cone,
    `Manin.unitary_example_slice,
    `Manin.unitary_example_alpha,
    `Manin.unitary_example_trace_pairing,
    `Manin.unitary_example_trace_sum,
    `Manin.unitary_example_involution,
    `Manin.unitary_example_trace_zero,
    `Manin.unitary_example_trace_chart,
    `Manin.unitary_example_trace_classify,
    `Manin.unitary_example_abelian,
    `Manin.unitary_example_linearity,
    `Manin.unitary_example_hom_trace,
    `Manin.unitary_example_polynomial_line,
    `Manin.unitary_example_polynomial_nonzero,
    `Manin.unitary_example_finrank,
    `Manin.unitary_example_polynomial_trace,
    `Manin.unitary_example_split_map_tmul,
    `Manin.unitary_example_split_surjective,
    `Manin.unitary_example_split_tmul,
    `Manin.unitary_example_split_trace,
    `Manin.unitary_example_split_form,
    `Manin.unitary_example_split_coefficients,
    `Manin.unitary_example_weight_mul,
    `Manin.unitary_example_weight_inverse,
    `Manin.unitary_example_diag_mul,
    `Manin.unitary_example_affine_comp,
    `Manin.unitary_example_hom_identity,
    `Manin.unitary_example_hom_comp,
    `Manin.unitary_example_affine_scale,
    `Manin.unitary_example_hom_transition,
    `Manin.unitary_example_hom_scale,
    `Manin.unitary_example_hom_add,
    `Manin.unitary_example_hom_zero,
    `Manin.unitary_example_hom_infinity,
    `Manin.unitary_example_hom_open,
    `Manin.unitary_example_exp_move,
    `Manin.unitary_example_action_matrix,
    `Manin.unitary_example_affine_trace,
    `Manin.unitary_example_hom_ne_zero,
    `Manin.unitary_example_projective_identity,
    `Manin.unitary_example_projective_comp,
    `Manin.unitary_example_projective_open,
    `Manin.unitary_example_open_injective,
    `Manin.unitary_example_projective_infinity,
    `Manin.unitary_example_open_iff,
    `Manin.torus_product_factors,
    `Manin.torus_peyre_scale,
    `Manin.torus_ordinary_limit,
    `Manin.torus_unselected_limit,
    `Manin.torus_box_limit,
    `Manin.torus_box_bound,
    `Manin.continuous_torusWindow,
    `Manin.compact_torusWindow,
    `Manin.torusWindow_translate,
    `Manin.integral_torusWindow,
    `Manin.torus_mass_coefficient,
    `Manin.torus_mode_coefficient,
    `Manin.torus_mode_limit,
    `Manin.torus_averaged,
    `Manin.torus_common_kernel,
    `Manin.torus_bump_coefficient,
    `Manin.exists_torus_bump,
    `Manin.torus_modes_one,
    `Manin.torus_modes_mul,
    `Manin.torus_modes_star,
    `Manin.torus_modes_separate,
    `Manin.torus_modes_dense,
    `Manin.exists_torus_mode_approximation,
    `Manin.exists_torus_cutoff,
    `Manin.torusCutoff_continuous,
    `Manin.torusCutoff_measurable,
    `Manin.torusCutoff_compact,
    `Manin.torusCutoff_norm_le,
    `Manin.torusCutoff_add,
    `Manin.torusCutoff_smul,
    `Manin.torusCutoff_product,
    `Manin.torusCutoff_recover,
    `Manin.torusCutoff_restrict,
    `Manin.exists_torus_single_coefficient,
    `Manin.exists_torus_coefficient,
    `Manin.torus_cutoff_bound,
    `Manin.torus_cutoff_functional,
    `Manin.torus_control,
    `Manin.torus_approximation,
    `Manin.torus_expansion,
    `Manin.torus_direction,
    `Manin.torus_direction_ray,
    `Manin.torus_direction_neBot,
    `Manin.torus_direction_neBot_iff,
    `Manin.torus_deep_escape,
    `Manin.torus_direction_neBot_of_interior,
    `Manin.torus_direction_eq_deepFilter,
    `Manin.exists_torus_periodization,
    `Manin.torus_periodization_integral,
    `Manin.exists_torus_unfold,
    `Manin.torus_unfold_of_finite,
    `Manin.torus_periodize_enorm,
    `Manin.torus_unfold,
    `Manin.exists_torus_smoothing,
    `Manin.torus_smoothed,
    `Manin.torus_absolute,
    `Manin.torus_majorant,
    `Manin.torus_count_unfold,
    `Manin.torus_majorant_count,
    `Manin.torus_shrink,
    `Manin.torus_transport,
    `Manin.torus_conjugate,
    `Manin.torus_push,
    `Manin.torus_transfer_density,
    `Manin.torus_transfer,
    `Manin.unitary_tuple_norm_pos,
    `Manin.unitary_times_norm,
    `Manin.unitary_times_inj,
    `Manin.unitary_times_exists,
    `Manin.unitary_div_volume,
    `Manin.unitary_div_top,
    `Manin.unitary_population_division,
    `Manin.unitary_limit_division,
    `Manin.unitary_boxes_card,
    `Manin.unitary_boxes_limit,
    `Manin.unitary_box_main_pos,
    `Manin.unitary_boxes_bound,
    `Manin.unitary_volume_pos,
    `Manin.unitary_div_bound,
    `Manin.unitary_mem_places,
    `Manin.unitary_places_card,
    `Manin.unitary_place_dvd,
    `Manin.unitary_place_norm,
    `Manin.unitary_place_norm_dvd_cases,
    `Manin.unitary_place_norm_cases,
    `Manin.unitary_dvd_tuple_iff,
    `Manin.unitary_no_hits,
    `Manin.unitary_omitted_not_dvd,
    `Manin.unitary_atom_ne,
    `Manin.unitary_atom_same,
    `Manin.unitary_atom_norm,
    `Manin.unitary_atom_dvd,
    `Manin.unitary_hits_atom_iff,
    `Manin.unitary_hits_atom,
    `Manin.unitary_collision_iff,
    `Manin.unitary_unique_hit,
    `Manin.unitary_places_product,
    `Manin.unitary_avoid_limit,
    `Manin.unitary_sieve_step,
    `Manin.unitary_finite_sieve,
    `Manin.unitary_population_mono,
    `Manin.unitary_population_cover,
    `Manin.unitary_population_or,
    `Manin.unitary_prime_bound,
    `Manin.unitary_square_bound,
    `Manin.unitary_sieve_factor_pos,
    `Manin.unitary_sieve_factor_bound,
    `Manin.unitary_sieve_product,
    `Manin.unitary_sieve_cover,
    `Manin.unitary_sieve_limit,
    `Manin.unitary_square_tail,
    `Manin.unitary_scalar_pos,
    `Manin.unitary_scalar,
    `Manin.unitary_vary_classes,
    `Manin.unitary_scalar_lower,
    `Manin.unitary_weight_one,
    `Manin.unitary_chebyshev,
    `Manin.unitary_log_reciprocal,
    `Manin.unitary_log_bound,
    `Manin.unitary_prescription_norm,
    `Manin.unitary_prescription_dvd,
    `Manin.unitary_prescription_free,
    `Manin.unitary_prescription,
    `Manin.unitary_prescription_population,
    `Manin.unitary_residual_bound,
    `Manin.unitary_residual_limit,
    `Manin.unitary_prime_weight,
    `Manin.unitary_log_weight,
    `Manin.unitary_marking_linear,
    `Manin.unitary_original_top,
    `Manin.unitary_div_weights,
    `Manin.torus_variation,
    `Manin.torus_enlarge,
    `Manin.torusBallWeight_nonneg,
    `Manin.torus_ball_bound,
    `Manin.torus_variation_weight,
    `Manin.torus_original_bound,
    `Manin.torus_remove,
    `Manin.torus_partial_sum,
    `Manin.torus_weighted_transfer,
    `Manin.torus_average_transport,
    `Manin.torus_motion,
    `Manin.torus_pair,
    `Manin.torus_pair_bound,
    `Manin.torus_partial,
    `Manin.torus_adelic,
    `Manin.translatedAlong_of_toric,
    `Manin.boxMass_of_toric_upper,
    `Manin.toric_limits,
    `Manin.torus_period_bound,
    `Manin.torus_smooth_bound,
    `Manin.torus_smooth_limit,
    `Manin.toric_identity,
    `Manin.torus_box_expansion,
    `Manin.torus_smooth_of_boxes,
    `Manin.torus_partial_of_boxes,
    `Manin.relative_torus,
    `Manin.unitary_least_slot,
    `Manin.unitary_slot_reciprocals,
    `Manin.unitary_disjoint_control,
    `Manin.unitary_margin_loss,
    `Manin.unitary_slot_margins,
    `Manin.unitary_endpoint,
    `Manin.unitary_endpoint_slot,
    `Manin.unitary_endpoint_round,
    `Manin.unitary_endpoint_final,
    `Manin.unitary_endpoint_vanish,
    `Manin.unitary_deletion_bound,
    `Manin.unitary_deletion_small,
    `Manin.unitary_strip,
    `Manin.unitary_strip_product,
    `Manin.unitary_strip_relative,
    `Manin.unitary_ratio,
    `Manin.unitary_ratio_prior,
    `Manin.unitary_ratio_bound,
    `Manin.unitary_endpoint_volume,
    `Manin.unitary_enlarged_subset,
    `Manin.unitary_prescription_scale,
    `Manin.unitary_enlarged_prescription,
    `Manin.unitary_enlarged_bound,
    `Manin.unitary_enlarged_card,
    `Manin.unitary_enlarged_unused,
    `Manin.unitary_grid,
    `Manin.unitary_round_error,
    `Manin.unitary_grid_admissible,
    `Manin.unitary_grid_slots,
    `Manin.unitary_scale_of_slot,
    `Manin.unitary_scale_bounds,
    `Manin.unitary_scale_gap,
    `Manin.unitary_scale_cost,
    `Manin.unitary_scale_beta,
    `Manin.unitary_scale_power,
    `Manin.unitary_scale_depth,
    `Manin.unitary_scale_decay,
    `Manin.unitary_contact_weights,
    `Manin.unitary_contact_restrict,
    `Manin.unitary_split_contact,
    `Manin.unitary_full_contact,
    `Manin.relative_degree_unique,
    `Manin.relativeFiberEquiv_fst,
    `Manin.relativeFiberEquiv_snd,
    `Manin.relativeFiberEquiv_symm,
    `Manin.relativeFiberAt_apply,
    `Manin.relativeFiberAt_symm,
    `Manin.relative_weight_on_pair,
    `Manin.relative_weight_factor,
    `Manin.relative_weight_constant_iff,
    `Manin.relative_weight_constant_ne_zero,
    `Manin.relative_weight_subtract,
    `Manin.relative_correction,
    `Manin.relative_center_coeff,
    `Manin.relative_center_common,
    `Manin.relative_center_pole,
    `Manin.relativeQ_ne_zero,
    `Manin.relative_differential,
    `Manin.relative_variation,
    `Manin.relative_fiber_variation,
    `Manin.relative_maximum,
    `Manin.relative_clear_extra,
    `Manin.relative_survive,
    `Manin.relative_order_lower,
    `Manin.relative_order_obstruction,
    `Manin.relative_order_sum,
    `Manin.relative_order_sum_unit,
    `Manin.relative_order_subring,
    `Manin.relative_extend,
    `Manin.relativeQ_restrict,
    `Manin.relative_detect,
    `Manin.relative_select,
    `Manin.relative_exact_order,
    `Manin.relative_pole,
    `Manin.relative_differential_kernel,
    `Manin.relative_derivation_of_differential,
    `Manin.relative_tangent_leibniz,
    `Manin.relative_tangent_one,
    `Manin.relative_tangent_detect,
    `Manin.relative_tangent_separation,
    `Manin.relative_etale_derivation,
    `Manin.relative_derivation_transport,
    `Manin.relative_partial,
    `Manin.relative_partial_of_top,
    `Manin.relative_finite_derivation,
    `Manin.relative_finite_differential,
    `Manin.relative_finite_over_basis,
    `Manin.relative_field_kernel,
    `Manin.relative_open_one,
    `Manin.relative_open_detect,
    `Manin.relative_smooth_pole,
    `Manin.relative_signed_degree,
    `Manin.relative_order_drop,
    `Manin.relative_leading_residue,
    `Manin.relative_drop_from_forms,
    `Manin.relative_character_pole,
    `Manin.relative_regular_iff_range,
    `Manin.relative_regular_pow,
    `Manin.relative_regular_correction,
    `Manin.relative_survive_local,
    `Manin.unitary_example_trace_weights,
    `Manin.unitary_example_leading_nonzero,
    `Manin.unitary_example_rescale,
    `Manin.unitary_example_pole,
    `Manin.unitary_example_punctured_card,
    `Manin.unitary_example_level,
    `Manin.unitary_example_fraction,
    `Manin.unitary_example_order_parameter,
    `Manin.unitary_example_order_trace,
    `Manin.unitary_example_order_dvr,
    `Manin.unitary_example_tangent_nonzero,
    `Manin.unitary_example_chart_order,
    `Manin.unitary_example_normal_scale,
    `Manin.unitary_example_normal_leading,
    `Manin.unitary_example_fiber_polynomial,
    `Manin.unitary_example_fiber_partial,
    `Manin.unitary_example_fiber_regular,
    `Manin.unitary_example_initial,
    `Manin.relative_slice_preimage,
    `Manin.relative_slice_compact_open,
    `Manin.relative_slice_locally_constant,
    `Manin.relative_slice_partition,
    `Manin.exists_relative_tube_labels,
    `Manin.relative_slice_raw,
    `Manin.relative_fixed_mass,
    `Manin.relative_bad_dim_zero,
    `Manin.relative_bad_count,
    `Manin.relative_bad_fraction,
    `Manin.relative_bad_card,
    `Manin.relative_exponent_cast,
    `Manin.relative_exponent_injOn,
    `Manin.relative_polynomial_ne_zero,
    `Manin.relative_polynomial_degree,
    `Manin.relative_multiplier_ne_zero,
    `Manin.relative_polynomial_eval,
    `Manin.relative_laurent_zero,
    `Manin.relative_laurent_fraction,
    `Manin.relative_clopen_ext,
    `Manin.relative_fixed_haar,
    `Manin.relative_units_card,
    `Manin.relative_torus_card,
    `Manin.relative_good_card,
    `Manin.relative_mass,
    `Manin.relative_split_divergence,
    `Manin.relative_chord,
    `Manin.relative_moment_off_diagonal,
    `Manin.relative_moment,
    `Manin.relative_direction,
    `Manin.relative_mean_bound,
    `Manin.relative_group_fibers,
    `Manin.relative_fibers_sum,
    `Manin.relative_tube_integral,
    `Manin.relative_weighted,
    `Manin.relative_residue_value,
    `Manin.relative_residue_coset,
    `Manin.relative_residue_phase,
    `Manin.relative_event_level,
    `Manin.relative_coset,
    `Manin.relative_critical,
    `Manin.relative_shift,
    `Manin.relative_two_estimates,
    `Manin.relative_cover_count,
    `Manin.relative_chart_fraction,
    `Manin.relative_level_fraction,
    `Manin.relative_counts,
    `Manin.relative_product_marginal,
    `Manin.relative_fixed_project,
    `Manin.relative_fixed_product,
    `Manin.exists_relative_operator,
    `Manin.sliceAt_of_relative,
    `Manin.relative_layer_square,
    `Manin.relative_rate,
    `Manin.relative_square,
    `Manin.relative_phases,
    `Manin.relative_rectangle_mem,
    `Manin.relative_indicator_nonneg,
    `Manin.relative_indicator_slice,
    `Manin.relative_rectangle_preimage,
    `Manin.relative_indicator_measurable,
    `Manin.relative_indicator_density,
    `Manin.relative_indicator_window,
    `Manin.relative_indicator_finite,
    `Manin.relative_rectangle_pi,
    `Manin.relative_rectangle_measurable,
    `Manin.relative_rectangle_mass,
    `Manin.relative_rectangle_pos,
    `Manin.relative_rectangle_outside,
    `Manin.relative_rectangle_cond,
    `Manin.relative_rectangle_restrict,
    `Manin.relative_rectangle_scale,
    `Manin.relative_scalar,
    `Manin.relative_count_integral,
    `Manin.relative_fubini,
    `Manin.relative_window,
    `Manin.relative_sum,
    `Manin.relative_product_sum,
    `Manin.relative_profile_replace,
    `Manin.relative_profile_locally_constant,
    `Manin.relative_clopen_support,
    `Manin.relative_decompose,
    `Manin.relative_average,
    `Manin.relative_join,
    `Manin.relative_application,
    `Manin.relative_brauer,
    `Manin.relative_cells_square,
    `Manin.relative_restricted_slice,
    `Manin.relative_central_phase,
    `Manin.relative_integrable_recovery,
    `Manin.relative_window_integrable,
    `Manin.relative_complex,
    `Manin.relative_boxes,
    `Manin.relative_limit,
    `Manin.translatedAlong_of_relative_uniform,
    `Manin.relative_uniform_of_quotient,
    `Manin.translatedAlong_of_relative_weak,
    `Manin.relative_mixed_invariant,
    `Manin.relative_mixed_translate,
    `Manin.relative_mixed_domain,
    `Manin.relative_mixed_normalization,
    `Manin.relative_pairing,
    `Manin.relative_density,
    `Manin.relative_group_integral,
    `Manin.relative_counting,
    `Manin.relative_deep,
    `Manin.relative_end,
    `Manin.relative_end_shift,
    `Manin.relative_mixed_conjugate,
    `Manin.relative_mixed_quotient,
    `Manin.relativeMixedLattice_apply,
    `Manin.relative_mixed_discrete,
    `Manin.relative_mixed_countable,
    `Manin.relative_mixed_closed,
    `Manin.relative_ratios_at_points,
    `Manin.relative_metric_ratios,
    `Manin.relative_orbit_continuous,
    `Manin.relative_action,
    `Manin.relative_groupHeight,
    `Manin.relative_groupHeight_chart,
    `Manin.relative_mixed_finite,
    `Manin.relative_mixed_positive,
    `Manin.relative_mixed_haar,
    `Manin.relative_mixed_actions,
    `Manin.relative_unfold,
    `Manin.relative_criterion,
    `Manin.mem_bigCritical,
    `Manin.bigSlack_zero_iff,
    `Manin.big_ratio_le,
    `Manin.bigA_pos,
    `Manin.bigCritical_nonempty,
    `Manin.bigB_pos,
    `Manin.big_effective_iff,
    `Manin.big_threshold,
    `Manin.bigSlack_nonneg,
    `Manin.bigSlack_pos,
    `Manin.big_ratio_lt,
    `Manin.big_uniform_gap,
    `Manin.big_allowance_iff,
    `Manin.bigFace_convex,
    `Manin.bigFace_extreme,
    `Manin.bigFace_zero,
    `Manin.bigFace_least,
    `Manin.bigCriticalRestriction_surjective,
    `Manin.bigFace_span,
    `Manin.bigFace_codimension,
    `Manin.big_stabilizer_iff,
    `Manin.big_stabilizer_anti,
    `Manin.big_stage_sup,
    `Manin.big_stage_exhaust,
    `Manin.big_stage_minimal,
    `Manin.big_stabilizer_minimal,
    `Manin.big_stabilization,
    `Manin.big_projection_eq,
    `Manin.big_projection_mul,
    `Manin.big_section,
    `Manin.big_factor_mul,
    `Manin.big_fiber_translate,
    `Manin.big_stabilizer_fiber,
    `Manin.big_quotient_descent,
    `Manin.big_quotient_regular,
    `Manin.big_stabilizer_ne_bot,
    `Manin.big_stabilizer_top,
    `Manin.big_sharp_mul,
    `Manin.big_sharp_not_mem,
    `Manin.big_sharp_pole,
    `Manin.mem_bigOther,
    `Manin.big_projection_apply,
    `Manin.big_projection_axis,
    `Manin.big_projection_height,
    `Manin.big_projection_mono,
    `Manin.big_projection_nonneg,
    `Manin.big_projection_lower,
    `Manin.big_gain_pos,
    `Manin.big_gain_zero,
    `Manin.continuous_bigGain,
    `Manin.big_gain_product,
    `Manin.big_gain_height,
    `Manin.big_gain_le_one,
    `Manin.big_gain_axis,
    `Manin.big_gain_critical,
    `Manin.big_critical_contact,
    `Manin.big_gain_log,
    `Manin.big_gain_uniform,
    `Manin.big_fiber_summable,
    `Manin.big_fiber_limit,
    `Manin.big_count_partition,
    `Manin.big_count_subset,
    `Manin.big_count_tight,
    `Manin.big_count,
    `Manin.big_packing,
    `Manin.big_count_truncate,
    `Manin.big_escape,
    `Manin.big_translate_mass,
    `Manin.big_escape_bound,
    `Manin.big_scale_pos,
    `Manin.big_scale_mul,
    `Manin.big_volume_mul,
    `Manin.big_tail_scale,
    `Manin.big_count_asymptotic,
    `Manin.big_volume_upper,
    `Manin.big_volume_ratio,
    `Manin.big_volume_delete,
    `Manin.big_product_tail,
    `Manin.big_union_bound,
    `Manin.big_union_split,
    `Manin.big_projected_tight_of_boxes,
    `Manin.big_compact_box,
    `Manin.big_projected_tight,
    `Manin.big_place_ball,
    `Manin.big_place_bound,
    `Manin.big_adelic_tight,
    `Manin.big_local_bump,
    `Manin.big_bump_capture,
    `Manin.big_conditional_complement,
    `Manin.big_local_tight,
    `Manin.big_local_tight_of_integrals,
    `Manin.big_application,
    `Manin.big_orthant_base_preserving,
    `Manin.big_orthant_height,
    `Manin.big_orthant_scale_map,
    `Manin.big_orthant_map,
    `Manin.big_orthant_unit,
    `Manin.big_simplex_mass,
    `Manin.big_simplex_dual,
    `Manin.big_simplex_height,
    `Manin.big_simplex_directions,
    `Manin.big_simplex,
    `Manin.big_simplex_of_generators,
    `Manin.big_euler_factor_eq,
    `Manin.big_euler_archimedean,
    `Manin.big_euler_modify,
    `Manin.big_euler_product,
    `Manin.big_euler_tested,
    `Manin.big_euler_ratio,
    `Manin.big_constant_eq_leading,
    `Manin.big_constant_simplex,
    `Manin.big_volume_constant,
    `Manin.big_prefactor_pos,
    `Manin.big_constant_pos,
    `Manin.big_constant_tested,
    `Manin.big_constant_comparison,
    `Manin.big_local_ratio,
    `Manin.big_slab_mass,
    `Manin.big_slab_tail,
    `Manin.big_slab_finite,
    `Manin.big_slab_transfer,
    `Manin.big_vague_interval,
    `Manin.big_angular_interval,
    `Manin.big_angular_limit,
    `Manin.big_height_finite,
    `Manin.big_height_limit,
    `Manin.big_volume_asymptotic,
    `Manin.big_volume_simplex,
    `Manin.big_test_slabs,
    `Manin.big_test_mass,
    `Manin.big_test_angular,
    `Manin.big_test_height_limit,
    `Manin.big_test_limit,
    `Manin.big_product_test_limit,
    `Manin.big_compact_test_limit,
    `Manin.big_nonneg_products_one,
    `Manin.big_nonneg_products_mul,
    `Manin.big_nonneg_products_star,
    `Manin.big_nonneg_algebra_span,
    `Manin.big_nonneg_separates_points,
    `Manin.big_dense_nonneg_products,
    `Manin.big_scalar_stage_of_products,
    `Manin.big_scalar_stage_of_balls,
    `Manin.big_stage_of_angular,
    `Manin.big_tube_rect,
    `Manin.big_tube_mass,
    `Manin.big_tube_push,
    `Manin.big_tube_sharp,
    `Manin.big_volume_eventually_pos,
    `Manin.big_rescale_test,
    `Manin.big_sandwich,
    `Manin.big_height_sandwich,
    `Manin.big_weight_sandwich,
    `Manin.big_shift_integrable,
    `Manin.big_smoothed_bound,
    `Manin.big_smoothed_limit,
    `Manin.big_remove_bump,
    `Manin.big_filter_lower,
    `Manin.big_remove,
    `Manin.big_unfold_indicator,
    `Manin.big_unfold_ball,
    `Manin.big_rational_test,
    `Manin.big_exp_compare,
    `Manin.big_shift_windows,
    `Manin.big_shift_distortion,
    `Manin.big_height_continuous,
    `Manin.big_local_continuous,
    `Manin.big_local_variation,
    `Manin.big_fixed_test,
    `Manin.big_fixed_count,
    `Manin.big_fixed_remove,
    `Manin.big_coordinate_integral,
    `Manin.big_mean_of_stages,
    `Manin.big_mean_of_balls,
    `Manin.big_period_quotient,
    `Manin.big_period_of_mean,
    `Manin.big_rational_of_mean,
    `Manin.big_critical_card,
    `Manin.big_coefficient_volume,
    `Manin.big_coefficient_ratio,
    `Manin.big_coefficient_test,
    `Manin.big_explicit,
    `Manin.big_weighted_le,
    `Manin.big_weighted_finite,
    `Manin.big_weighted_cell,
    `Manin.big_weighted_height,
    `Manin.big_retain_injective,
    `Manin.big_retain_contact,
    `Manin.big_retain_mass,
    `Manin.big_retain_weight,
    `Manin.big_retain_cover,
    `Manin.localEstimate_of_cells_eps,
    `Manin.big_cell_errors,
    `Manin.big_cell_mass_bound,
    `Manin.big_discard_cell,
    `Manin.big_discard_bound,
    `Manin.big_critical_mass,
    `Manin.big_reweight_map,
    `Manin.big_vector_disintegrate,
    `Manin.big_weighted_projection,
    `Manin.measurable_bigHeightDensity,
    `Manin.big_height_disintegrate,
    `Manin.big_compare_finite,
    `Manin.big_box_one,
    `Manin.big_compare_set,
    `Manin.big_partition_compare,
    `Manin.big_local_estimate,
    `Manin.big_base_density,
    `Manin.big_base_weighted,
    `Manin.big_base_rectangle,
    `Manin.big_base_reference,
    `Manin.big_base_map,
    `Manin.measurable_bigFiberVector,
    `Manin.big_fiber_reference,
    `Manin.big_base_estimate,
    `Manin.big_local_comparison,
    `Manin.big_orthant_bound,
    `Manin.big_grid_weight,
    `Manin.big_slab_of_boxes,
    `Manin.big_ray_closed,
    `Manin.big_ray_frontier,
    `Manin.big_ray_positive,
    `Manin.big_ray_tendsto,
    `Manin.big_ray_outside,
    `Manin.big_ray_ae,
    `Manin.big_ray_norm_integral,
    `Manin.big_ray_bound,
    `Manin.big_ray_zero,
    `Manin.big_ray_support,
    `Manin.big_sigmaFinite_of_boxes,
    `Manin.big_ray_integrable,
    `Manin.big_ray_fubini,
    `Manin.big_transverse,
    `Manin.big_log_angular,
    `Manin.big_log_plain,
    `Manin.big_box_volume,
    `Manin.big_box_test,
    `Manin.big_index_volume,
    `Manin.big_index_integral,
    `Manin.big_index_boxes,
    `Manin.big_index_translated,
    `Manin.big_index_contact,
    `Manin.big_local_estimate_reindex,
    `Manin.big_index_height,
    `Manin.big_index_product,
    `Manin.big_projected_test,
    `Manin.big_projected_input,
    `Manin.big_integral_hp,
    `Manin.big_integral_ha,
    `Manin.big_integral_reindex,
    `Manin.big_integral_full,
    `Manin.big_integral_group,
    `Manin.big_integral_fiber,
    `Manin.big_euler_summable,
    `Manin.big_base_weight_mass,
    `Manin.big_euler_local,
    `Manin.big_real_product,
    `Manin.big_field_zeta_pos,
    `Manin.big_field_tests,
    `Manin.big_field_plain,
    `Manin.big_adelic_input,
    `Manin.big_adelic_test,
    `Manin.big_integrable_fibers,
    `Manin.big_exceptional_of_integrable,
    `Manin.big_exceptional_group,
    `Manin.big_exceptional_fiber,
    `Manin.big_exceptional_of_ratios,
    `Manin.big_exceptional_coordinates,
    `Manin.big_exceptional_projection,
    `Manin.big_prefix_meas,
    `Manin.big_stage_meas,
    `Manin.big_prefix_restrict,
    `Manin.big_prefix_unique,
    `Manin.big_map_density,
    `Manin.big_pi_integral,
    `Manin.big_pi_density,
    `Manin.big_stage_product,
    `Manin.big_stage_measurable,
    `Manin.big_tilted_prefix,
    `Manin.big_restricted_density,
    `Manin.big_density_map,
    `Manin.big_haar_box_sigmaFinite,
    `Manin.big_haar_box,
    `Manin.big_haar_box_pi,
    `Manin.big_initial_meas,
    `Manin.big_initial_invariant,
    `Manin.big_haar_prefix,
    `Manin.big_local_power_exp,
    `Manin.big_local_power_sum,
    `Manin.big_local_power_add,
    `Manin.big_power_product,
    `Manin.big_projected_sum,
    `Manin.big_local_power_meas,
    `Manin.big_raw_tilt,
    `Manin.big_one_point_embedding,
    `Manin.big_extend_zero,
    `Manin.big_compact_of_products,
    `Manin.big_weak_cutoff,
    `Manin.big_weak_of_compact,
    `Manin.big_weak_product,
    `Manin.big_weak_balls,
    `Manin.big_weak_places,
    `Manin.big_weak_volume,
    `Manin.big_support,
    `Manin.big_raw_block,
    `Manin.big_volume_law,
    `Manin.big_place_zeta_pos,
    `Manin.big_place_zeta,
    `Manin.big_places_support,
    `Manin.big_places_block,
    `Manin.big_places_of_cofinal,
    `Manin.big_places,
    `Manin.big_compact_moments,
    `Manin.big_scalar_of_marginals,
    `Manin.big_cond_density,
    `Manin.big_slice_of_tube,
    `Manin.big_ball_phases_of_split,
    `Manin.big_ball_phase_of_tubes,
    `Manin.big_ball_mean,
    `Manin.big_rational_of_blocks,
    `Manin.unitary_beta_range,
    `Manin.unitary_fixed_choice,
    `Manin.unitary_fixed_grid,
    `Manin.unitary_marked_rounds,
    `Manin.unitary_list_scales,
    `Manin.unitary_list_full,
    `Manin.unitary_list_gap,
    `Manin.unitary_list_modulus,
    `Manin.unitary_list_upper,
    `Manin.unitary_list_cost,
    `Manin.unitary_list_position_gap,
    `Manin.unitary_list_discard,
    `Manin.UnitaryMeshBlock.fullScale,
    `Manin.unitary_mesh_block,
    `Manin.unitary_mesh_subset,
    `Manin.unitary_mesh_lower,
    `Manin.unitary_mesh_cap,
    `Manin.unitary_mesh_contact,
    `Manin.unitary_frame_scale,
    `Manin.unitary_list_mesh,
    `Manin.unitary_final_mesh,
    `Manin.big_sharp_law,
    `Manin.big_sharp_critical,
    `Manin.big_sharp_transfer,
    `Manin.big_sharp_shell,
    `Manin.big_tube_of_sharp_chart,
    `Manin.big_sharp_total_mass,
    `Manin.big_sharp_mass_of_localEstimate,
    `Manin.big_split_of_sharp_family,
    `Manin.big_split_of_sharp_primes,
    `Manin.big_weighted_base,
    `Manin.big_normalized_base,
    `Manin.big_fiber_density,
    `Manin.big_integral_continuous_of_relative,
    `Manin.big_fiber_continuous_of_law,
    `Manin.big_fiber_continuous,
    `Manin.big_projection_law,
    `Manin.big_projected_marginal,
    `Manin.big_tail_integral,
    `Manin.big_tail_weights,
    `Manin.big_projected_count,
    `Manin.big_window_count,
    `Manin.big_window_point_injective,
    `Manin.big_window_projection_point,
    `Manin.big_window_cover,
    `Manin.big_window_keep_nonempty,
    `Manin.big_window_count_of_cosets,
    `Manin.big_window_limit_of_cosets,
    `Manin.big_ordinary_class,
    `Manin.big_residue_pos,
    `Manin.big_arithmetic_lower,
    `Manin.big_arithmetic_blocks,
    `Manin.big_arithmetic_volume,
    `Manin.big_arithmetic_count,
    `Manin.big_pack_disjoint,
    `Manin.big_pack_open,
    `Manin.big_windows_of_finite,
    `Manin.big_finite_balls_of_packing,
    `Manin.big_finite_balls,
    `Manin.big_conjugate_mul,
    `Manin.big_conjugate_ratios,
    `Manin.big_conjugate_metric,
    `Manin.big_conjugate_orbit,
    `Manin.big_closure_compact,
    `Manin.big_closure_open,
    `Manin.big_conjugate_open,
    `Manin.big_closure_action,
    `Manin.big_conjugate_action,
    `Manin.big_closure_delete,
    `Manin.big_closure_delete_weighted,
    `Manin.big_single_factor,
    `Manin.big_delete_product,
    `Manin.big_sigmaFinite_of_prefix,
    `Manin.big_prefix_height,
    `Manin.big_prefix_sigmaFinite,
    `Manin.big_prefix_sFinite,
    `Manin.big_delete_coordinate,
    `Manin.big_delete_at,
    `Manin.big_deleted_height,
    `Manin.big_deleted_place,
    `Manin.big_arithmetic_rational,
    `Manin.big_arithmetic_mass,
    `Manin.big_split_of_sharp_charts,
    `Manin.big_split_of_sharp_places,
    `Manin.big_delete_apply,
    `Manin.big_pack_coset_finite,
    `Manin.big_pack_open_windows,
    `Manin.big_pack_apply,
    `Manin.big_section_finite,
    `Manin.big_counting,
    `Manin.schubert_affine_open,
    `Manin.schubert_principal_chart,
    `Manin.schubert_open_scalar_point,
    `Manin.schubert_affine_inter,
    `Manin.schubert_height_image,
    `Manin.schubert_count,
    `Manin.schubert_weyl,
    `Manin.schubert_cell_injective,
    `Manin.schubert_cell_range,
    `Manin.schubert_word_telescope,
    `Manin.schubert_transition,
    `Manin.schubert_product_invariant,
    `Manin.schubert_word_map,
    `Manin.schubert_boundary_mk,
    `Manin.schubert_coset_right_one,
    `Manin.schubert_coset_right_mul,
    `Manin.schubert_last_product,
    `Manin.schubert_word_right_one,
    `Manin.schubert_word_right_mul,
    `Manin.schubert_word_equivariant,
    `Manin.schubert_boundary_right,
    `Manin.schubert_pairing,
    `Manin.schubert_word_reverse,
    `Manin.schubert_beta_root,
    `Manin.schubert_beta_coroot,
    `Manin.schubert_inverse_pairing,
    `Manin.schubert_prefix_pairing,
    `Manin.schubert_reflection_step,
    `Manin.schubert_weight_zero,
    `Manin.schubert_string,
    `Manin.schubert_transverse,
    `Manin.schubert_order,
    `Manin.schubert_coefficients,
    `Manin.schubert_gamma,
    `Manin.schubert_anderson,
    `Manin.schubert_refine_at,
    `Manin.schubert_refine,
    `Manin.schubert_refine_matrix,
    `Manin.schubert_critical_equiv_val,
    `Manin.schubert_common_critical,
    `Manin.schubert_coefficient,
    `Manin.schubert_bigA,
    `Manin.schubert_critical_iff,
    `Manin.schubert_bigB,
    `Manin.schubert_descent,
    `Manin.schubert_cell_count,
    `Manin.schubert_relative_count,
    `Manin.hom_orbit_fiber,
    `Manin.hom_fiber_iff,
    `Manin.hom_has_lift,
    `Manin.hom_period_descends,
    `Manin.hom_period_coset,
    `Manin.hom_period_translate,
    `Manin.hom_period_eq,
    `Manin.hom_lperiod_eq,
    `Manin.hom_period_integrable_iff,
    `Manin.hom_period_bounded,
    `Manin.hom_character_shift,
    `Manin.hom_character_map,
    `Manin.hom_density_cancel,
    `Manin.hom_density_shift,
    `Manin.hom_unfold_nonneg,
    `Manin.hom_unfold_integral,
    `Manin.hom_apply_nonneg,
    `Manin.hom_apply_integral,
    `Manin.unitary_mark_place_choice,
    `Manin.unitary_mark_fixed,
    `Manin.unitary_mark_injective,
    `Manin.unitary_mem_mark_primes,
    `Manin.unitary_mark_primes_card,
    `Manin.unitary_mark_mass,
    `Manin.unitary_mark_eligible,
    `Manin.unitary_mark_linear,
    `Manin.unitary_mark_place_at,
    `Manin.unitary_mark_scale,
    `Manin.unitary_mark_hits,
    `Manin.unitary_mark_m_pos,
    `Manin.unitary_mem_mark_choices,
    `Manin.unitary_mark_choices_card,
    `Manin.unitary_marked_nonneg,
    `Manin.unitary_marked_forget,
    `Manin.unitary_marked_empty,
    `Manin.unitary_mark_test_collision,
    `Manin.unitary_mark_divisor_norm,
    `Manin.unitary_mark_reinsert,
    `Manin.unitary_marked_reinsert,
    `Manin.unitary_mem_mark_pair_primes,
    `Manin.unitary_mark_pair_eligible,
    `Manin.unitary_mark_pair_linear,
    `Manin.unitary_mark_pair_place_at,
    `Manin.unitary_mark_pair_hits,
    `Manin.unitary_mark_first_moment,
    `Manin.unitary_mark_second_moment,
    `Manin.unitary_mark_first_reciprocal,
    `Manin.unitary_mark_pair_reciprocal,
    `Manin.unitary_mark_pair_inner,
    `Manin.unitary_mark_second_reciprocal,
    `Manin.unitary_mark_pair_weights,
    `Manin.unitary_mark_prior_division,
    `Manin.unitary_mark_prior_test,
    `Manin.unitary_mark_probability_nonneg,
    `Manin.unitary_mark_probability,
    `Manin.unitary_mark_probability_sum,
    `Manin.unitary_mark_fixed_exact,
    `Manin.unitary_mark_divided_bound,
    `Manin.unitary_mark_fixed_error,
    `Manin.unitary_mark_forget_error,
    `Manin.unitary_mark_fixed_unmarked,
    `Manin.unitary_mark_ratio_uniform,
    `Manin.unitary_mark_fixed_uniform,
    `Manin.unitary_mark_fixed_limit,
    `Manin.unitary_mark_pair_mass,
    `Manin.unitary_mark_diagonal_primes,
    `Manin.unitary_mark_L1_sq,
    `Manin.unitary_mark_weight_uniform,
    `Manin.unitary_mark_moments_uniform,
    `Manin.unitary_mark_grid_loss,
    `Manin.unitary_mark_grid_margins,
    `Manin.unitary_mark_grid_limits,
    `Manin.unitary_mark_moments_limit,
    `Manin.unitary_mark_fixed_moments,
    `Manin.unitary_mark_mesh_exists,
    `Manin.unitary_mark_cell_bounds,
    `Manin.unitary_mark_mesh_slots,
    `Manin.unitary_mark_mesh_reinsert,
    `Manin.unitary_mark_mesh_scale_eq,
    `Manin.unitary_mark_mesh_scale,
    `Manin.unitary_mark_mesh_strip,
    `Manin.unitary_mark_mesh_uniform,
    `Manin.unitary_mark_mesh_law,
    `Manin.unitary_mark_mesh_marked,
    `Manin.unitary_mark_mesh_limit,
    `Manin.unitary_hit_weight_sum,
    `Manin.unitary_hit_forget,
    `Manin.unitary_hit_test_times,
    `Manin.unitary_hit_marked_bound,
    `Manin.unitary_used_empty,
    `Manin.unitary_hit_ratio_bound,
    `Manin.unitary_hit_domination,
    `Manin.unitary_mark_endpoint_bounds,
    `Manin.unitary_mark_endpoint_eq,
    `Manin.unitary_mark_mesh_endpoint,
    `Manin.unitary_block_mass_eq,
    `Manin.unitary_mem_block_choices,
    `Manin.unitary_mark_block_mem,
    `Manin.unitary_block_pos,
    `Manin.unitary_block_contact,
    `Manin.unitary_block_probability_sum,
    `Manin.unitary_block_probability,
    `Manin.unitary_block_sum,
    `Manin.unitary_block_share_sum,
    `Manin.unitary_enlarged_average_eq,
    `Manin.unitary_enlarged_average_one,
    `Manin.unitary_enlarged_measure_nonneg,
    `Manin.unitary_enlarged_measure_bound,
    `Manin.unitary_enlarged_test_collision,
    `Manin.unitary_enlarged_test_bound,
    `Manin.unitary_hit_enlarged_domination,
    `Manin.unitary_enlarged_local_one,
    `Manin.unitary_enlarged_local_average_eq,
    `Manin.unitary_hit_enlarged_local,
    `Manin.unitary_marking_place,
    `Manin.unitary_marking_atom,
    `Manin.unitary_mark_coherent,
    `Manin.unitary_mark_coherent_at,
    `Manin.unitary_marked_partial,
    `Manin.unitary_unused_hits,
    `Manin.unitary_unused_density,
    `Manin.unitary_marked_partial_reinsert,
    `Manin.unitary_unused_density_nonneg,
    `Manin.unitary_unused_expansion,
    `Manin.unitary_unused_box_bound,
    `Manin.unitary_unused_measure_nonneg,
    `Manin.unitary_unused_mass,
    `Manin.unitary_unused_domination,
    `Manin.unitary_unused_local_one,
    `Manin.unitary_unused_local_mass,
    `Manin.unitary_unused_local_average_eq,
    `Manin.unitary_unused_local_domination,
    `Manin.unitary_mark_slice_disjoint,
    `Manin.unitary_marked_slice_pair,
    `Manin.unitary_marked_slice_measure,
    `Manin.unitary_deleted_normalize,
    `Manin.unitary_marked_delete,
    `Manin.unitary_mark_round_cost,
    `Manin.unitary_mark_round_limits,
    `Manin.unitary_marked_delete_pair,
    `Manin.unitary_deletion_domination,
    `Manin.unitary_deletion_average_eq,
    `Manin.unitary_deletion_outer_mass,
    `Manin.unitary_deletion_residual_norm,
    `Manin.unitary_intervening_card,
    `Manin.unitary_active_card,
    `Manin.unitary_deletion_count,
    `Manin.unitary_initial_deletion_count,
    `Manin.unitary_mark_transition_uniform,
    `Manin.unitary_mark_tail_empty,
    `Manin.unitary_mark_tail,
    `Manin.unitary_mark_depth_scales,
    `Manin.unitary_mark_deletion_limits,
    `Manin.unitary_mark_final_weights,
    `Manin.unitary_mark_final_grid,
    `Manin.unitary_mark_final_scales,
    `Manin.unitary_mark_final_cells,
    `Manin.unitary_mark_final_mesh,
    `Manin.unitary_mark_final_fibre,
    `Manin.unitary_mark_final_partition,
    `Manin.unitary_mark_final_compare,
    `Manin.unitary_actual_support,
    `Manin.unitary_actual_primeToIdeal,
    `Manin.unitary_actual_residue,
    `Manin.unitary_actual_residue_family,
    `Manin.unitary_actual_residue_coset,
    `Manin.unitary_actual_prime_count,
    `Manin.unitary_actual_prime_data,
    `Manin.unitary_actual_first_contact,
    `Manin.unitary_mark_divisions,
    `Manin.unitary_mark_deletion_law,
    `Manin.unitary_mark_final_handoff,
    `Manin.unitary_mark_handoff,
    `Manin.unitary_actual_narrow_label,
    `Manin.unitary_actual_narrow,
    `Manin.unitary_actual_exponent_support,
    `Manin.unitary_actual_euler_factors,
    `Manin.unitary_actual_euler_strict,
    `Manin.unitary_actual_euler,
    `Manin.unitary_actual_euler_convolution,
    `Manin.unitary_actual_idele,
    `Manin.unitary_actual_idele_support,
    `Manin.unitary_actual_idele_phase,
    `Manin.unitary_actual_idele_windows,
    `Manin.unitary_actual_idele_family,
    `Manin.unitary_torus_log_eval,
    `Manin.unitary_torus_norm_one,
    `Manin.unitary_torus_principal,
    `Manin.unitary_torus_class_log_mk,
    `Manin.unitary_torus_class_eval,
    `Manin.unitary_torus_kernel_compact,
    `Manin.unitary_torus_arch_pair,
    `Manin.unitary_torus_log_surjective,
    `Manin.unitary_torus_order_scale,
    `Manin.unitary_torus_form_mass,
    `Manin.unitary_torus_reference_mass,
    `Manin.unitary_torus_trace_error,
    `Manin.unitary_torus_rational_groups,
    `Manin.unitary_torus_rational_error,
    `Manin.unitary_torus_restrict_invariant,
    `Manin.unitary_torus_valuation_fixed,
    `Manin.unitary_torus_valuation_orbit,
    `Manin.unitary_torus_boundary_eval,
    `Manin.unitary_torus_boundary_transpose,
    `Manin.unitary_torus_real_boundary_eval,
    `Manin.unitary_torus_integral_section,
    `Manin.unitary_torus_boundary_surjective,
    `Manin.unitary_torus_boundary_kernel,
    `Manin.unitary_torus_covolume,
    `Manin.unitary_torus_multiplicative_haar,
    `Manin.unitary_torus_discriminant,
    `Manin.unitary_torus_counting_scale,
    `Manin.unitary_torus_norm_log,
    `Manin.unitary_torus_norm_logs,
    `Manin.unitary_torus_zero_rank,
    `Manin.unitary_torus_disintegration,
    `Manin.unitary_torus_measure_index,
    `Manin.unitary_torus_ono_mass,
    `Manin.unitary_torus_measure_section,
    `Manin.unitary_torus_measure,
    `Manin.unitary_boundary_character_diagonal,
    `Manin.unitary_boundary_class_power,
    `Manin.unitary_torus_pullback_zero,
    `Manin.unitary_boundary_pullback_zero,
    `Manin.unitary_boundary_pullback_exponent,
    `Manin.unitary_torus_extend_restrict,
    `Manin.unitary_torus_finite_section,
    `Manin.unitary_torus_extend_unique,
    `Manin.unitary_boundary_lift_iff,
    `Manin.unitary_boundary_lift,
    `Manin.unitary_torus_boundary_order,
    `Manin.unitary_torus_selected_order,
    `Manin.unitary_torus_restriction_extend,
    `Manin.unitary_torus_restriction_zero,
    `Manin.unitary_torus_selected_iff,
    `Manin.unitary_torus_selected_surjective,
    `Manin.unitary_torus_selected_kernel,
    `Manin.unitary_torus_finite_orders,
    `Manin.unitary_torus_selected_orthogonality,
    `Manin.unitary_boundary_log_module,
    `Manin.unitary_torus_boundary_place,
    `Manin.unitary_torus_boundary_global,
    `Manin.unitary_boundary_arch_log,
    `Manin.unitary_boundary_arch_section,
    `Manin.unitary_boundary_arch_trivial,
    `Manin.unitary_torus_idele_descent,
    `Manin.unitary_torus_idele_selected_iff,
    `Manin.unitary_torus_idele_family,
    `Manin.unitary_torus_idele_support,
    `Manin.unitary_torus_selected_idele_family,
    `Manin.unitary_torus_idele_contact,
    `Manin.unitary_torus_idele_geometric,
    `Manin.unitary_torus_idele_prime_data,
    `Manin.unitary_torus_window_row,
    `Manin.unitary_torus_first_contact,
    `Manin.unitary_torus_idele_windows,
    `Manin.unitary_torus_idele_window,
    `Manin.unitary_torus_selected_windows,
    `Manin.unitary_torus_local_estimate,
    `Manin.unitary_torus_trivial_rows,
    `Manin.unitary_torus_rows,
    `Manin.unitary_torus_rows_window,
    `Manin.unitary_torus_peyre_factors,
    `Manin.unitary_torus_product,
    `Manin.unitary_torus_box,
    `Manin.entropy_gain_nonneg,
    `Manin.entropy_step_pos,
    `Manin.entropy_grid_block,
    `Manin.entropy_step_loss,
    `Manin.entropy_grid_gain,
    `Manin.entropy_fiber_pos,
    `Manin.entropy_relative_mem,
    `Manin.entropy_sample,
    `Manin.entropy_excess_bounds,
    `Manin.entropy_refinement_gain,
    `Manin.entropy_refinement_mono,
    `Manin.entropy_refinement_summable,
    `Manin.entropy_refinement,
    `Manin.entropy_excess_telescope,
    `Manin.entropy_excess_increment,
    `Manin.unitary_torus_fourier_orthogonality,
    `Manin.unitary_torus_fourier_coeff,
    `Manin.unitary_torus_fourier_haar,
    `Manin.unitary_torus_fourier_scale,
    `Manin.unitary_torus_fourier_measure,
    `Manin.unitary_torus_fourier_brauer,
    `Manin.unitary_torus_quotient_test,
    `Manin.unitary_torus_quotient_measure,
    `Manin.unitary_torus_counting_injective,
    `Manin.unitary_torus_periodize,
    `Manin.unitary_torus_selected_neighborhood,
    `Manin.unitary_torus_bump,
    `Manin.unitary_torus_unfold_ae,
    `Manin.unitary_torus_unfold,
    `Manin.unitary_torus_jacobian,
    `Manin.unitary_torus_partial,
    `Manin.unitary_actual_inactive_tuple,
    `Manin.unitary_actual_inactive_rows,
    `Manin.unitary_actual_inactive_indexing,
    `Manin.unitary_actual_inactive_strict,
    `Manin.unitary_actual_inactive_euler,
    `Manin.unitary_actual_inactive_convolution,
    `Manin.unitary_actual_inactive_phase,
    `Manin.unitary_mark_initial_threshold,
    `Manin.unitary_mark_initial_comparison,
    `Manin.unitary_mark_grid_limits_bracketed,
    `Manin.unitary_mark_round_limits_bracketed,
    `Manin.unitary_mark_deletion_limits_bracketed,
    `Manin.unitary_mark_handoff_bracketed,
    `Manin.entropy_auxiliary_swap_earlier,
    `Manin.entropy_auxiliary_swap_stage,
    `Manin.entropy_auxiliary_swap_original,
    `Manin.entropy_auxiliary_swap_copy,
    `Manin.entropy_auxiliary_swap_weight,
    `Manin.entropy_auxiliary_swap_prefix,
    `Manin.hom_brauer_sum_split,
    `Manin.hom_brauer_card,
    `Manin.hom_brauer_norm_sub_le,
    `Manin.hom_brauer_isLittleO,
    `Manin.hom_brauer_limit_iff,
    `Manin.hom_brauer_norm,
    `Manin.hom_brauer_eval_sum,
    `Manin.hom_brauer_average,
    `Manin.hom_brauer_set_subset,
    `Manin.hom_brauer_eval_split,
    `Manin.hom_brauer_measurableSet,
    `Manin.hom_brauer_orbit_sum,
    `Manin.hom_brauer_integrable,
    `Manin.hom_brauer_bounded,
    `Manin.hom_brauer_push,
    `Manin.hom_brauer_extending_sum,
    `Manin.hom_brauer_window_split,
    `Manin.hom_brauer_window_error,
    `Manin.hom_brauer_window_reduction,
    `Manin.hom_brauer_window_limit,
    `Manin.hom_brauer_comparisonMean,
    `Manin.hom_brauer_adelic_split,
    `Manin.hom_brauer_adelic_reduction,
    `Manin.hom_brauer_orbit_terms,
    `Manin.hom_brauer_bumpError,
    `Manin.hom_brauer_example_bridge,
    `Manin.hom_brauer_example_strict,
    `Manin.hom_brauer_example_escape,
    `Manin.hom_brauer_example_discontinuous,
    `Manin.hom_brauer_example_box,
    `Manin.hom_brauer_example_integral,
    `Manin.hom_brauer_example_line,
    `Manin.hom_brauer_example_window,
    `Manin.hom_brauer_example_untwisted,
    `Manin.hom_brauer_example_ramified,
    `Manin.hom_brauer_example_limit]
  -- Lean 4.19.0, Lean/Util/CollectAxioms.lean. Follow the checked kernel
  -- environment, not the elaborator or the source-level dependency graph.
  let deps (c : Name) : Array Name :=
    match env.checked.get.find? c with
    | some (.defnInfo v)   => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.thmInfo v)    => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.ctorInfo v)   => v.type.getUsedConstants
    | some (.recInfo v)    => v.type.getUsedConstants
    | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
    | some (.axiomInfo _) | some (.quotInfo _) | none => #[]
  let visited := s.visited.toList
  let mut parents : Std.HashMap Name (List Name) := {}
  for c in visited do
    for d in deps c do
      parents := parents.alter d (fun old => some (c :: old.getD []))
  -- For each axiom separately compute all its ancestors as a least fixed
  -- point. Reaching a cycle from any one of its nodes reaches every node.
  let mut reaches : Array (Name × Std.HashSet Name) := #[]
  for a in s.axioms do
    let mut seen : Std.HashSet Name := {}
    let mut todo := [a]
    for _ in [:visited.length + 1] do
      if todo.isEmpty then break
      let mut next := []
      for c in todo do
        if seen.contains c then continue
        seen := seen.insert c
        for p in parents[c]?.getD [] do
          next := p :: next
      todo := next
    unless todo.isEmpty do throwError "Axiom propagation did not stabilize for {a}"
    reaches := reaches.push (a, seen)
  for n in requested do
    unless unique.contains n && (env.checked.get.find? n).isSome do
      throwError "Not an audited project declaration: {n}"
    let axs := reaches.filterMap fun (a, seen) => if seen.contains n then some a else none
    if axs.isEmpty then
      logInfo m!"'{n}' does not depend on any axioms"
    else
      logInfo m!"'{n}' depends on axioms: {axs.qsort Name.lt |>.toList}"

/- Check direct references between registered theorem and data types and values.
The work plan may record intermediate steps or extra prerequisites.
This check intentionally follows register paths through open data nodes too.
The separate name audit and check.py validate coverage and acyclicity. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut graph : Std.HashMap String (Array String) := {}
  let mut ids : Std.HashMap String String := {}
  for line in (← IO.FS.readFile "Dependencies.tsv").splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length < 7 || cols[0]! == "id" then continue
    let deps := if cols[5]! == "-" then #[] else (cols[5]!.splitOn ",").toArray
    graph := graph.insert cols[0]! deps
    if cols[2]! == "checked" then ids := ids.insert cols[4]! cols[0]!
  let mut sources := 0
  let mut links := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !(`Manin).isPrefixOf m then continue
    for ci in md.constants do
      let source? : Option (Name × Expr × Expr) :=
        match ci with
        | .thmInfo info => some (info.name, info.value, info.type)
        | .defnInfo info => some (info.name, info.value, info.type)
        | _ => none
      let some (name, value, type) := source? | continue
      let some src := ids[name.toString]? | continue
      sources := sources + 1
      let mut seen : Std.HashSet String := {}
      let mut todo := graph[src]!
      for _ in [:graph.size] do
        if todo.isEmpty then break
        let mut next := #[]
        for id in todo do
          if seen.contains id then continue
          seen := seen.insert id
          next := next ++ graph[id]!
        todo := next
      let mut counted : Std.HashSet String := {}
      for dep in value.getUsedConstants ++ type.getUsedConstants do
        let some dst := ids[dep.toString]? | continue
        if counted.contains dst then continue
        counted := counted.insert dst
        links := links + 1
        unless seen.contains dst do
          throwError "Outside dependency plan: {name} ({src}) uses {dep} ({dst})"
  unless sources == ids.size && sources > 0 do
    throwError "Found {sources} declaration sources for {ids.size} registered proofs and data"
  logInfo m!"Checked {links} direct references among {sources} registered declarations against the dependency plan"

#check Manin.isCompact_dualSlice
#check Manin.count_asymptotic_of_formula5
#check Manin.formula5_of_truncation
#check Manin.count_asymptotic_of_truncation
#check Manin.formula5_of_intervalTests_and_boxes
#check Manin.count_asymptotic_of_intervalTests_and_boxes
#check Manin.formula5_of_comparison
#check Manin.count_and_closure_of_formula5
#check Manin.jointLimit_of_chart
#check Manin.sectionFour_of_localizedMeasures
#check Manin.count_upper_of_smoothing
#check Manin.sectionFour_of_vagueProducts
#check Manin.vagueProducts_of_translated
#check Manin.sectionFour_of_translated
#check Manin.sectionFour_of_translated_and_smoothing
#check Manin.sectionFour_of_generators
#check Manin.translatedAlong_of_family
#check Manin.formula4Along_of_translated
#check Manin.moving_and_compact_of_comparison
#check Manin.commonLimits_of_comparison
#print Manin.CommonLimits
#check Manin.tendsto_jointSum
#check Manin.translatedAlong_of_metricShift
#check Manin.commonLimits_of_shiftedComparison
#check Manin.movingFormula4_of_shiftedComparison
#print Manin.MetricShift
#check Manin.sum_integral_brauer_box
#check Manin.meanLimit_of_untwisted
#check Manin.commonLimits_of_adelicComparison
#check Manin.movingFormula4_of_adelicComparison
#check Manin.integral_groupWeight
#check Manin.upper_of_groupVolume
#check Manin.upper_of_groupBoundary
#check Manin.exists_rightLevel_bump
#check Manin.commonLimits_of_periodComparison
#check Manin.map_inverseHeightMeasure
#check Manin.integral_limitSlice
#check Manin.sliceConvergence_of_tripleTests
#check Manin.vagueSlice_of_translated
#print Manin.SliceConvergence
#check Manin.tendsto_ideal_series
#check Manin.tendsto_ray_series_of_power_saving
#check Manin.tendsto_hecke_series
#check Manin.uniform_place_bound
#check Manin.exceptional_place_bound
#check Manin.uniform_place_boxes
#check Manin.tendsto_coprime_series
#check Manin.tendsto_numberField_series
#print Manin.RayClassEstimate
#check Manin.ideal_totient_ratio
#check Manin.tendsto_deleted_prime_series
#check Manin.regularizedLimit_of_prime_contacts
#check Manin.corrected_mass
#check Manin.partitionVariationLE_limit
#check Manin.partitionVariationLE_error
#check Manin.regularProduct_perm
#check Manin.regularProduct_cancel_localInverse
#check Manin.atomicInverse_apply
#check Manin.respectsLowerSets_of_tendsto
#print Manin.RegularizedLimit
#print Manin.PartitionVariationLE
#print Manin.KernelMeasure
#check Manin.kernelMeasure_orthant_of_uniformSetLimit
#check Manin.eventually_ideal_sum_stable
#check Manin.tendsto_corrected_action
#check Manin.translated_limit_of_exhaustion
#check Manin.exists_tensor_limit
#check Manin.regularProduct_localInverse_expansion
#check Manin.eventually_inverse_eq_ideal
#check Manin.volumeBoxBound_of_majorants
#check Manin.translatedMajorants_of_cylinders
#check Manin.translated_twist_of_cylinders
#check Manin.goodFactors_of_contacts
#check Manin.finiteVolumeLimit_of_euler
#print Manin.CylinderFormula
#print Manin.EulerIndexing
#print Manin.GoodFactors
#print Manin.FiniteVolumeLimit
#check Manin.eulerIndexing_of_finsupp
#check Manin.volumeBoxBound_of_cylinders
#check Manin.twisted_limit_of_cylinders
#check Manin.existsUnique_restricted_ambient
#check Manin.restrictedMeasure_marginal
#check Manin.restrictedMeasure_cylinderFormula
#check Manin.volumeBoxBound_restricted
#check Manin.twisted_limit_restricted
#check Manin.prod_idealExponentEquiv
#check Manin.finiteVolumeLimit_of_contacts
#print Manin.ContactSeries
#print Manin.restrictedMeasure
#check Manin.log_idealNorm_eq_sum
#check Manin.idealWeight_eq_prod
#check Manin.volumeBoxBound_of_contacts
#check Manin.twisted_volume_of_contacts
#print Manin.ValidRow
#print Manin.LocalEstimate
#print Manin.firstContact
#check Manin.exists_primeListing
#check Manin.dvd_primeModulus_iff
#check Manin.primeIndexEquiv_absNorm
#check Manin.eulerCoordinate_of_rayClassEstimate
#check Manin.eulerCoordinate_hecke
#check Manin.validRow_arithmetic
#check Manin.contactSeries_of_localEstimate
#check Manin.volumeBoxBound_of_rows
#check Manin.twisted_volume_of_rows
#check Manin.validRow_of_primeSupport
#check Manin.rayResidue_primeModulus_complex
#check Manin.boxMeasure_eq_of_compact_tests
#print Manin.RowExpansion
#print Manin.BorelExpansion
#print Manin.FieldCountInput
#print Manin.SimplePoleTauberian
#print Manin.IdealContinuations
#print Manin.TateComparison
#print Manin.TwistInput
#print Manin.TwistBounds
#check Manin.tendsto_degreeOne_count
#check Manin.rayResidue_largerModulus_complex
#check Manin.hasProd_mass_of_contacts
#check Manin.kernelMeasure_of_limit
#check Manin.borelExpansion_of_fields
#check Manin.volumeBoxBound_of_fields
#check Manin.twisted_volume_of_fields
#check Manin.twisted_volume_of_fields_zero
#check Manin.hasSum_heckeCoeff
#check Manin.hecke_cancellation_of_tate
#check Manin.twistInput_of_tate

#print Manin.OrderFormulas
#print Manin.ExceptionalCover
#print Manin.ResidueCount
#print Manin.BranchLifts
#print Manin.ReductionFibers
#print Manin.BranchSums
#print Manin.BoundaryVolumeLimit
#check Manin.relativePrime_equal_norm_iff
#check Manin.order_ratio_of_determinant_errors
#check Manin.phase_integral_of_branchLifts
#check Manin.localEstimates_of_goodReduction
#check Manin.boundaryVolumeLimit_of_products
#check Manin.untwistedLimit_of_boundary
#check Manin.volumeBoxBound_transport
#check Manin.tendsto_volume_transport
#check Manin.norm_open_count_error
#check Manin.pairedEstimates_of_goodReduction
#check Manin.normalizedFactor_eq_artin
#check Manin.artin_main_term

#print Manin.PlaceData
#print Manin.ProductFactors
#print Manin.ProductModel
#check Manin.unramified_volume_of_fields
#check Manin.tendsto_field_zero_of_purity
#check Manin.localInputs_of_placeData
#check Manin.volume_of_productModel
#check Manin.adelicVolume_of_productModels
#check Manin.volumeInputs_of_productModels
#check Manin.uniform_deletion_tail_of_inv_sq
#check Manin.uniform_nonintegral_mass
#check Manin.peyre_test_integral
#check Manin.exists_peyre_mass_of_artin
#check Manin.productFactors_of_peyre
#check Manin.volume_of_peyre_models

#print Manin.LayerBCH
#print Manin.LocalLayer
#check Manin.additive_map_of_layer
#check Manin.first_layer_contraction
#check Manin.layer_commutator
#check Manin.cofinite_localLayer
#check Manin.cofinite_higher_contraction
#check Manin.integrable_unitary_orbit
#check Manin.central_phase_on_translated_average
#check Manin.higher_slice_contraction
#check Manin.integral_prod_weighted_slice_replace
#check Manin.sliceProduct_bounds
#check Manin.integral_slice_independent
#check Manin.exists_slice_product_lt
#check Manin.slice_vanishing
#print Manin.CylinderInduction
#print Manin.LowerStageTests
#check Manin.exists_slice_cylinder_partition
#check Manin.cylinderInduction_of_lower_stage
#print Manin.BCHExpansion
#check Manin.layerBCH_of_expansion
#check Manin.log_additive_mod_derived_of_expansion
#check Manin.tendsto_mass_of_lower_stage
#check Manin.slice_vanishing_of_lower_stage

#print Manin.ScalarStageTests
#print Manin.SliceSplit
#print Manin.PhaseSlices
#check Manin.slice_orbit_independent
#check Manin.exists_slice_operators
#check Manin.slice_action_step
#check Manin.slice_eval_of_action
#check Manin.integral_sliceProduct
#check Manin.slice_phase_limit
#check Manin.lower_stage_of_scalar
#check Manin.lower_stage_all_continuous
#check Manin.averaging_of_stage_induction
#check Manin.phase_limit_of_slices
#check Manin.averaging_of_phase_slices

#check Manin.slice_density_integral

#print Manin.LevelAction
#print Manin.CentralAction
#print Manin.centralGenerators
#check Manin.exists_finite_level_of_action
#check Manin.orbit_mem_fourier_closure
#check Manin.central_stage_span
#check Manin.centralAction_of_chart
#check Manin.averaging_of_centralActions
#check Manin.contactTube_stable
#check Manin.contactTube_height
#check Manin.measureReal_contactTube_of_equal_parts
#check Manin.relative_mass_contactTube
#check Manin.split_contact_rate
#check Manin.cond_real_tube_point_lift
#check Manin.shell_phase_shifts
#check Manin.shell_coset_estimate
#print Manin.ShellPoint
#check Manin.shell_two_estimates
#check Manin.shell_tube_bounds

#print Manin.nilWindow
#print Manin.sliceLevel
#print Manin.admissible
#print Manin.SliceAt
#check Manin.nil_scalar_of_volume
#check Manin.nil_mean_of_centralActions
#check Manin.nil_box_uniform_bound
#check Manin.nil_box_compact
#check Manin.nil_groupWeight_variation
#check Manin.hasCompactSupport_groupWeight
#check Manin.nil_group_equicontinuous
#check Manin.nil_unfold
#check Manin.nil_uniform_of_unfold
#check Manin.nil_uniform_groupWeight
#check Manin.nil_box_of_volume
#check Manin.nil_mean_and_uniform
#check Manin.slice_divergence_of_split_contact
#check Manin.sliceSplit_of_window_action
#check Manin.admissible_slice_average
#check Manin.exists_tube_labels
#check Manin.exists_tube_operator
#check Manin.phaseSlices_of_local
#check Manin.sliceAt_of_tube
#check Manin.sliceAt_empty
#check Manin.nil_phases_of_split
#check Manin.nil_deep_translated
#check Manin.nil_counting_of_uniform
#check Manin.untwistedLimit_of_lifted_coordinates
#check Manin.isOpenPosMeasure_smul_infinitePi
#check Manin.nil_counting_of_actions
#check Manin.split_reciprocals_of_density
#check Manin.groupHeight_nilShift
#check Manin.nil_angular_fixed
#check Manin.nilShift_window_sandwich
#check Manin.normalizedShell_card_of_formula5
#check Manin.nil_angular_joint_one
#check Manin.nil_angular_uniform
#check Manin.integral_nil_exp_weight
#check Manin.nil_smooth_fixed
#check Manin.nil_smooth_error
#check Manin.nil_smooth_uniform
#check Manin.nil_translates_of_actions
#check Manin.nil_boundary_approx
#check Manin.nil_uniform_of_majorants
#check Manin.measure_nilLocalBad
#check Manin.nil_angular_null
#check Manin.nil_smooth_null
#check Manin.nil_local_tests_of_actions
#check Manin.measure_zero_mvPolynomial
#check Manin.boundary_polynomial_charts_null
#check Manin.chart_polynomial_of_algebraic
#check Manin.boundary_finite_extension_charts_null
#check Manin.orbit_eq_iff_comap
#check Manin.orbit_eq_of_polynomial_charts
#check Manin.peyreProbability_openProbability_eq_map
#check Manin.nil_place_data
#check Manin.nil_mass_of_places
#check Manin.nil_model_of_presentation
#check Manin.nil_mass_of_presentation
#check Manin.nil_volume_of_presentations
#check Manin.nilLocalTest_orbit_apply
#check Manin.nil_distribution_of_presentations
#check Manin.sliceLevel_of_centralGenerator
#check Manin.orbit_mass_of_raw
#check Manin.orbit_mass_contactTube_of_equal_parts
#check Manin.sliceAt_of_nilTubeAt
#check Manin.nil_phase_of_tubes
#check Manin.nil_distribution_of_split_tubes
#check Manin.nil_reciprocals_of_prime_set
#check Manin.cond_tube_inverse_height
#check Manin.map_raw_inverse_height
#check Manin.tube_pullback_phase
#check Manin.integrable_tube_pullback
#check Manin.exists_tube_representation
#check Manin.nil_operator_of_shell
#check Manin.nil_shell_bounds
#check Manin.nil_shell_sizes
#check Manin.nil_shell_of_residue
#check Manin.nil_tube_of_chart
#check Manin.nil_split_of_residues
#check Manin.nil_distribution_of_residues
#check Manin.nil_error_of_listing
#check Manin.nil_raw_mass_of_presentation
#check Manin.nil_family_of_primes
#check Manin.inertiaDeg_one_of_split
#check Manin.exists_place_absNorm_of_split_extension
#check Manin.degree_one_split
#check Manin.nil_prime_set_of_split_count
#check Manin.nil_distribution_of_split_primes
#check Manin.summable_exponent_products
#check Manin.ideal_density_zero_of_summable
#check Manin.summable_ideals_of_primes
#check Manin.summable_primes_of_selection
#check Manin.eventually_split_of_place_absNorm
#check Manin.lattice_box_count
#check Manin.ideal_reciprocals_of_box
#check Manin.numberField_prime_divergence
#check Manin.galois_split_reciprocals
#check Manin.nil_distribution_of_galois_primes
#check Manin.exists_affine_pole
#check Manin.bad_affine_chart_of_no_extension
#check Manin.exists_chart_pole_of_regular_on_open
#check Manin.proper_constants_of_point
#check Manin.no_extension_of_identity
#check Manin.discrete_of_normal_dim_one
#check Manin.pole_order_all_parameters
#check Manin.boundary_pole_of_identity
#check Manin.boundary_component_of_dim_one
#check Manin.pole_affine_neighborhood
#check Manin.pole_equation_of_boundary_pole
#check Manin.pole_component_of_identity
#check Manin.ramificationIdx_one_of_split_extension
#check Manin.split_descends
#check Manin.norm_prime_unramified
#check Manin.norm_rat_split
#check Manin.split_quotient_equiv
#check Manin.rational_dense_of_congruences
#check Manin.padic_comparison
#check Manin.completion_of_absolute_degree_one
#check Manin.completion_of_split_extension
#check Manin.split_integer_identification
#check Manin.nil_local_completion
#check Manin.exists_padic_shell_character
#check Manin.padic_shell_toZModPow
#check Manin.padic_last_digit
#check Manin.exists_padic_shell_parameters
#check Manin.exists_standard_padic_character
#check Manin.padic_coset_toZMod
#check Manin.padicDigitShift_mod_pow
#check Manin.padic_shift_preserving
#check Manin.padic_leading_coset
#check Manin.shell_point_of_padic
#check Manin.padic_shell_estimates
#check Manin.padic_higher_layer
#check Manin.nil_residue_of_padic
#check Manin.exists_padic_estimates
#check Manin.padic_numerator_rational
#check Manin.padic_numerator_series
#check Manin.padic_unit_fiber_measureReal
#check Manin.padic_prod_shift_preserving
#check Manin.chart_transport_subset
#check Manin.padic_point_of_chart
#check Manin.padic_transverse_mass
#check Manin.padic_cell_mass
#check Manin.padic_chart_cond_law
#check Manin.padic_raw_cell
#check Manin.padic_partition
#check Manin.padic_tube_estimates
#check Manin.nil_residue_of_raw
#check Manin.exists_padic_haar_probability
#check Manin.padicTransverse_map
#check Manin.padicTransverse_mass
#check Manin.padic_raw_of_centered
#check Manin.padicOrderOne_preimage
#check Manin.padic_scale_zero_fiber
#check Manin.padic_disk_law_of_subset
#check Manin.padicUnscale_measurable
#check Manin.padic_scale_order_one
#check Manin.padic_scale_product
#check Manin.padic_scale_law
#check Manin.padic_disk_to_chart
#check Manin.padic_raw_of_disk
#check Manin.padicPunctured_restrict
#check Manin.padic_punctured_frame
#check Manin.padic_phase_continuous
#check Manin.padic_phase_norm
#check Manin.padic_phase_integrable
#check Manin.nil_residue_of_disks
#check Manin.padic_order_one_norm
#check Manin.padic_contact_clopen
#check Manin.padic_contact_stable
#check Manin.padic_contact_height
#check Manin.padic_disk_mass
#check Manin.padic_disk_relative
#check Manin.padic_contact_compact
#check Manin.padic_compact_open_tube
#check Manin.padic_joint_limit
#check Manin.padic_joint_quotient
#check Manin.local_fiber_measureReal
#check Manin.local_step_measureReal
#check Manin.local_shell_measureReal
#check Manin.local_contact_measureReal
#check Manin.local_square_bijective
#check Manin.local_square_card
#check Manin.local_square_locallyConstant
#check Manin.local_haar_contact
#check Manin.local_digit_cover
#check Manin.local_integer_compact
#check Manin.place_compact_of_residue
#check Manin.place_uniformizer_norm
#check Manin.place_order_one_norm
#check Manin.place_uniformizer_valuation
#check Manin.place_clear_denominator
#check Manin.place_global_surjective
#check Manin.place_residue_card
#check Manin.place_integer_compact
#check Manin.place_haar_contact
#check Manin.local_contact_map
#check Manin.nil_local_chart_of_disks
#check Manin.local_model_mass
#check Manin.place_tube_measure
#check Manin.formally_unramified_congr
#check Manin.unramified_fiber_injective
#check Manin.formally_smooth_step
#check Manin.adic_successive_limit
#check Manin.adic_compatible_algebra_lift
#check Manin.formally_smooth_adic_lift
#check Manin.formally_etale_residue_lift
#check Manin.padic_unramified_eval
#check Manin.etale_coordinates
#check Manin.padic_translated_numerator
#check Manin.padic_etale_lifts
#check Manin.padic_etale_numerator
#check Manin.continuous_of_formally_unramified
#check Manin.etale_point_eval
#check Manin.etale_homeomorph
#check Manin.padic_continuous_of_unramified
#check Manin.padic_etale_principal_part
#check Manin.etale_center_exists
#check Manin.etale_point_reduction_eq_iff
#check Manin.etale_point_reduction_locallyConstant
#check Manin.compact_principal_precomplete
#check Manin.place_adic_complete
#check Manin.place_etale_coordinates
#check Manin.place_etale_frame
#check Manin.place_etale_contact_norm
#check Manin.etale_equation_unit_change
#check Manin.exists_local_extension
#check Manin.local_residue_disk_equiv_none
#check Manin.local_disk_transport
#check Manin.local_model_disk_of_equiv
#check Manin.place_disk_equiv
#check Manin.place_metric_disk
#check Manin.exists_local_gluing
#check Manin.local_gluing_tag
#check Manin.local_contacts_eq
#check Manin.local_disk_of_tag
#check Manin.local_atlas_mass
#check Manin.proper_section_unique
#check Manin.proper_section_restrict
#check Manin.local_factor_of_residue
#check Manin.affine_section_lift
#check Manin.affine_generic_equiv
#check Manin.place_model_reduction_section
#check Manin.affine_residue_lift_iff
#check Manin.isOpen_affine_residue_fiber
#check Manin.affine_generic_image
#check Manin.generic_fiber_open
#check Manin.proper_reduction_action
#check Manin.generic_fiber_homeo
#check Manin.proper_reduction_chart
#check Manin.place_residue_isClopen
#check Manin.place_model_fiber
#check Manin.local_equation_span_at_residue
#check Manin.local_equation_order_iff
#check Manin.place_local_pullback
#check Manin.model_transition_eval
#check Manin.chart_overlap
#check Manin.model_contact_ideal
#check Manin.scheme_contact_stable
#check Manin.divisor_chart_iff
#check Manin.scheme_contact_in_chart
#check Manin.stratum_coverage
#check Manin.stratum_contacts
#check Manin.stratum_contact_mass
#check Manin.finite_scalarPoint_affine
#check Manin.finite_scalarPoint
#check Manin.place_stratum_cell
#check Manin.place_scheme_contact_mass
#check Manin.model_height
#check Manin.scheme_contact_height
#check Manin.divisor_ideal_transition
#check Manin.divisor_action_ideal
#check Manin.model_chart_density
#check Manin.proper_atlas_mass
#check Manin.narrowRel_refl
#check Manin.narrowRel_symm
#check Manin.narrowRel_iff_normalized
#check Manin.narrowRel_trans
#check Manin.narrowRel_mul
#check Manin.narrowClass_eq_iff
#check Manin.narrowClass_surjective
#check Manin.narrowClass_multiplicative
#check Manin.narrowClass_finite
#check Manin.narrow_residue_limit
#check Manin.narrow_estimate
#check Manin.narrow_field_input
#check Manin.narrow_field_count
#check Manin.narrow_character_mean
#check Manin.narrow_deleted_series
#check Manin.narrowClass_eq_iff_fraction
#check Manin.narrowPrincipal_local
#check Manin.narrowLocal_principal
#check Manin.narrowClass_eq_iff_local
#check Manin.narrowFraction_eq_iff
#check Manin.narrowFraction_representative
#check Manin.narrow_window
#check Manin.narrowFraction_denominator
#check Manin.narrowFraction_integral
#check Manin.narrow_uniformizer_exists
#check Manin.narrow_descent
#check Manin.narrow_idele_mean
#check Manin.narrowLocalUnits_of_dvd
#check Manin.narrow_conductor_limits
#check Manin.narrowSingleAdele_mul
#check Manin.narrow_infinite_trivial
#check Manin.narrow_adic_tendsto
#check Manin.narrow_idele_tendsto
#check Manin.narrow_conductor_exists
#check Manin.narrow_finite_descent
#check Manin.narrow_finite_limits
#check Manin.narrowOne_split
#check Manin.narrowOne_class_eq
#check Manin.narrowOne_residue_limit
#check Manin.narrowOne_residue
#check Manin.narrowOne_pullback
#check Manin.narrowOne_character_mean
#check Manin.narrowOne_finite_limits
#check Manin.narrow_finite_limits_all
#check Manin.ray_aligned_unit
#check Manin.ray_aligned_one
#check Manin.ray_aligned_mul
#check Manin.ray_aligned_inv
#check Manin.ray_local_units_iff
#check Manin.ray_real_place
#check Manin.ray_diagonal_iff
#check Manin.ray_unit_closure
#check Manin.ray_kernel_iff
#check Manin.ray_uniformizer_aligned
#check Manin.ray_uniformizer_count
#check Manin.ray_aligned_surjective
#check Manin.ray_milne_comparison
#check Manin.grs_totient_eq
#check Manin.grs_narrow_input
#check Manin.ray_literature_limits
#check Manin.narrowIdealWeight_multiplicative
#check Manin.narrowIdealWeight_prime
#check Manin.norm_narrowIdealWeight
#check Manin.eulerCoordinate_narrowIdealWeight
#check Manin.validRow_narrowIdealWeight
#check Manin.narrow_finite_valid_row
#check Manin.finite_weight_same_prime
#check Manin.finite_row_modulus
#check Manin.finite_character_row
#check Manin.finite_twist_bounds
#check Manin.validRow_finite_twist
#check Manin.finite_volume_of_fields_zero
#check Manin.finite_uniformizer_independent
#check Manin.finite_weight_uniformizer
#check Manin.finite_field_count_input
#check Manin.finite_volume_of_narrow_zero
#check Manin.unitaryArch_finite
#check Manin.unitaryArchNorm_mul
#check Manin.unitaryArchNorm_pos
#check Manin.unitaryArchNorm_arch
#check Manin.unitaryFiniteNorm_pos
#check Manin.unitaryFiniteNorm_mul
#check Manin.unitaryFiniteNorm_one
#check Manin.unitaryFiniteNorm_uniformizer
#check Manin.unitaryFiniteNorm_principal
#check Manin.unitaryIdealIdele_multiplicative
#check Manin.unitaryIdealIdele_prime
#check Manin.unitary_weight
#check Manin.unitary_weight_multiplicative
#check Manin.unitary_weight_norm
#check Manin.unitary_weight_prime
#check Manin.unitary_weight_conj
#check Manin.unitaryNorm_pos
#check Manin.unitaryNorm_mul
#check Manin.unitaryNorm_arch
#check Manin.unitaryNorm_principal
#check Manin.unitaryNorm_uniformizer
#check Manin.unitaryNorm_ideal
#check Manin.unitary_conj_character
#check Manin.unitary_tate_term
#check Manin.unitary_tate_comparison
#check Manin.unitary_cancellation_of_tate
#check Manin.unitary_cancellation
#check Manin.unitary_omitted_limits
#check Manin.unitary_twist_bounds
#check Manin.unitary_twist_input
#check Manin.unitary_valid_row
#check Manin.unitaryFullZeta_of_ordinary
#check Manin.unitary_delete
#check Manin.unitary_pole_mul
#check Manin.unitaryExtra_mem
#check Manin.unitaryRestrict_sum
#check Manin.unitary_one_nested
#check Manin.unitary_norm_term_mul
#check Manin.unitaryZetaFactor_diff
#check Manin.unitaryZetaFactor_residue
#check Manin.unitary_zeta_delete
#check Manin.unitary_deleted_zeta
#check Manin.unitaryZetaFactor_one
#check Manin.unitaryZetaFactor_pow
#check Manin.unitary_omitted_full
#check Manin.unitaryRestrict_val
#check Manin.fullZetaScaled_of_hasSum
#check Manin.ordinary_zeta_residue_limit
#check Manin.ordinary_zeta_residue
#check Manin.unitary_valid_row_full
#check Manin.unitaryFiniteNorm_continuous
#check Manin.unitaryArchNorm_continuous
#check Manin.unitaryArch_continuous
#check Manin.unitaryNorm_continuous
#check Manin.unitaryClassNorm_mk
#check Manin.unitaryClassNorm_pos
#check Manin.unitaryClassNorm_continuous
#check Manin.unitaryClass_character
#check Manin.unitary_reflect_diff
#check Manin.unitary_reflect_term
#check Manin.unitary_reflect_tate
#check Manin.unitary_single_cancellation
#check Manin.unitary_omitted_single
#check Manin.unitary_twist_single
#check Manin.unitary_row_single
#check Manin.unitary_nested_unramified
#check Manin.unitary_nested_weight
#check Manin.unitaryEuler_diff
#check Manin.unitaryEuler_ne
#check Manin.unitary_series_sum
#check Manin.unitary_series_delete
#check Manin.unitary_series_restore
#check Manin.unitary_tate_iff_on
#check Manin.unitary_comparison_delete
#check Manin.unitary_comparison_restore
#check Manin.unitary_nested_tate_iff
#check Manin.unitary_restored_cancellation
#check Manin.unitary_twist_restored
#check Manin.unitary_row_restored
#check Manin.unitary_small_powers
#check Manin.unitaryLocal_same
#check Manin.unitaryLocal_ne
#check Manin.unitaryLocal_continuous
#check Manin.unitaryLocal_conductor
#check Manin.unitary_real_phase
#check Manin.unitary_complex_phase
#check Manin.unitaryGaussian_continuous
#check Manin.unitaryGaussian_one_ne
#check Manin.unitary_test_unit
#check Manin.unitary_test_away
#check Manin.unitary_test_conductor
#check Manin.unitary_test_support
#check Manin.unitary_test_outside
#check Manin.unitary_test_one
#check Manin.unitary_local_prime
#check Manin.unitary_test_locally_constant
#check Manin.unitary_test_compact
#check Manin.valuation_integer_compact
#check Manin.valuation_test_compact
#check Manin.valuation_finite_integer_compact
#check Manin.valuation_finite_test_compact
#check Manin.valuation_restricted_finprod
#check Manin.valuation_finite_test_locally_constant
#check Manin.valuation_finite_bruhat
#check Manin.arch_local_data
#check Manin.unitary_euler_product
#check Manin.unitaryGamma_diff
#check Manin.unitaryGamma_ne
#check Manin.unitary_mellin
#check Manin.unitary_shell_sum
#check Manin.unitary_shell_product
#check Manin.unitary_ready
#check Manin.unitary_global_tate
#check Manin.unitary_lemma_8_1_aux
#check Manin.unitary_lemma_8_1
#check Manin.unitary_tail_units
#check Manin.unitary_finite_ramification
#check Manin.global_twist_input
#check Manin.global_unitary_row
#check Manin.unitaryBelow_dvd
#check Manin.unitary_modulus_mono
#check Manin.unitary_common_empty
#check Manin.unitary_common_support
#check Manin.unitary_common_cover
#check Manin.pole_count_deleted
#check Manin.pole_count
#check Manin.pole_ordinary_row
#check Manin.characterTwist_trivial
#check Manin.character_row
#check Manin.common_character_rows
#check Manin.character_volume_zero
#check Manin.local_disk_volume
#check Manin.local_atlas_fiber_volume
#check Manin.local_atlas_volume
#check Manin.local_atlas_fiber_measure
#check Manin.local_atlas_measure
#check Manin.local_atlas_finite
#check Manin.smooth_fiber_density
#check Manin.proper_model_volume
#check Manin.field_point_factor_iff
#check Manin.scalar_subscheme_card
#check Manin.scalar_complement_card
#check Manin.scalar_open_closed_card
#check Manin.scalar_open_estimate
#check Manin.scalar_affine_card
#check Manin.scalar_affine_card_of_iso
#check Manin.affine_volume_estimate
#check Manin.scalar_orbit_estimate
#check Manin.proper_orbit_volume
#check Manin.finite_mass_of_error
#check Manin.split_model_estimate
#check Manin.scalar_iso_card
#check Manin.split_point_estimate
#check Manin.disk_shift
#check Manin.disk_product_measurable_add
#check Manin.local_disk_shift
#check Manin.local_disk_shift_of_formula
#check Manin.chart_center_shift
#check Manin.chart_center_transport
#check Manin.etale_disk_coordinates_eq
#check Manin.etale_chart_center
#check Manin.etale_chart_pushforward
#check Manin.metric_at_center
#check Manin.smooth_chart_of_center
#check Manin.adapted_chart_of_center
#check Manin.scalar_point_map_injective
#check Manin.model_factors_iff_mem_scalar_range
#check Manin.proper_reduction_map
#check Manin.model_factors_proper_reduction
#check Manin.scheme_contact_subset_range
#check Manin.scheme_contact_image_preimage
#check Manin.map_cond_on_image
#check Manin.scheme_contact_cond
#check Manin.unitary_trivial_windows
#check Manin.unitary_enlarged_windows
#check Manin.unitary_family_windows
#check Manin.unitary_family_global
#check Manin.unitary_half_gaussian
#check Manin.unitary_real_mellin
#check Manin.unitary_real_integral
#check Manin.unitary_real_integrable
#check Manin.unitary_complex_mellin
#check Manin.unitary_complex_integral
#check Manin.unitary_complex_integrable
#check Manin.unitary_mellin_all
#check Manin.unitary_arch_integral
#check Manin.unitary_frequency
#check Manin.unitary_real_parameter
#check Manin.unitary_complex_parameter
#check Manin.unitary_matches_exists
#check Manin.unitary_simultaneous
#check Manin.mellin_volume_zero
#check Manin.homeo_of_same_image
#check Manin.puncture_homeo
#check Manin.restrict_disk_comap
#check Manin.puncture_measure
#check Manin.padic_disk_of_intrinsic
#check Manin.padic_disk_on_orbit
#check Manin.padic_etale_fiber
#check Manin.padic_open_integer
#check Manin.padic_model_residue
#check Manin.padic_model_fiber
#check Manin.orbit_iff_not_model_factors
#check Manin.orbit_puncture
#check Manin.orbit_puncture_in_chart
#check Manin.padic_model_normal
#check Manin.padic_model_order
#check Manin.padic_scheme_order
#check Manin.padic_scheme_orbit
#check Manin.padic_orbit_witness
#check Manin.padic_orbit_principal_part
#check Manin.padic_stratum_disjoint
#check Manin.padic_stratum_contacts
#check Manin.padic_scheme_disk
#check Manin.padic_stratum_estimates
#check Manin.padic_tangent_measure_map
#check Manin.padic_tangent_map
#check Manin.padic_full_disk_law
#check Manin.unitaryFiniteBorelSpace
#check Manin.unitaryStratum_zero
#check Manin.unitaryStratum_disjoint
#check Manin.unitaryStratum_union
#check Manin.unitaryStratum_measurable
#check Manin.unitary_uniformizer_exists
#check Manin.unitaryStratum_image
#check Manin.unitary_finite_haar
#check Manin.unitary_local_norm_one
#check Manin.unitary_omitted_integral
#check Manin.unitary_local_ratio
#check Manin.unitary_away_integral
#check Manin.unitary_gaussian_schwartz
#check Manin.unitary_schwartz_mul_pow
#check Manin.unitary_real_schwartz
#check Manin.unitary_complex_schwartz
#check Manin.unitary_tensor_schwartz
#check Manin.unitary_gaussian_tensor
#check Manin.unitary_real_box
#check Manin.unitary_complex_box
#check Manin.unitaryCylinder_measurable
#check Manin.unitaryCylinder_eventually
#check Manin.unitary_exhaust
#check Manin.unitary_compact_tail
#check Manin.unitary_box_mass
#check Manin.unitary_local_L1
#check Manin.unitary_transport_factorization
#check Manin.unitary_schwartz_continuation
#check Manin.unitary_simultaneous_of_transport
#check Manin.cylinder_volume_zero
#check Manin.biquad_square_hensel
#check Manin.biquad_zero_residue
#check Manin.biquad_square_lift
#check Manin.biquad_square_reduce
#check Manin.biquad_valuation_one_nonsquare
#check Manin.biquad_square_units
#check Manin.biquad_three_unit
#check Manin.biquad_three_valuations
#check Manin.biquad_three_obstruction
#check Manin.biquad_thirteen_residue
#check Manin.biquad_seventeen_residue
#check Manin.biquad_square_at_thirteen
#check Manin.biquad_square_at_seventeen
#check Manin.biquad_square_at_two
#check Manin.biquad_local_square
#check Manin.biquad_real_squares
#check Manin.biquad_root_integral
#check Manin.biquad_root_minpoly
#check Manin.biquad_simple_two
#check Manin.biquad_simple_one
#check Manin.biquad_simple_bounds
#check Manin.biquad_affine_basis
#check Manin.biquad_affine_square
#check Manin.biquad_nonsquare_adjoin
#check Manin.biquad_degree_tower
#check Manin.biquad_degree_four
#check Manin.biquad_square_adjoin_of_product
#check Manin.biquad_degree_le_two
#check Manin.biquad_degree_positive
#check Manin.biquad_simple_normal
#check Manin.biquad_galois
#check Manin.biquad_aut_card
#check Manin.biquad_distinct_primes_degree
#check Manin.biquad_global_first
#check Manin.biquad_global_second
#check Manin.biquad_three_degree
#check Manin.biquad_finite_degree
#check Manin.biquad_real_degree
#check Manin.biquad_decomposition_card
#check Manin.biquad_three_decomposition
#check Manin.biquad_finite_decomposition
#check Manin.biquad_real_decomposition
#check Manin.biquad_cocycle_left
#check Manin.biquad_cocycle_right
#check Manin.biquad_cocycle_double
#check Manin.biquad_cocycle_split
#check Manin.biquad_cross_add
#check Manin.biquad_cross_cocycle
#check Manin.biquad_cocycle_classes
#check Manin.biquad_sign_cases
#check Manin.biquad_sign_add
#check Manin.biquad_sign_injective
#check Manin.biquad_signs_injective
#check Manin.biquad_sign_equiv
#check Manin.biquad_restrict_sign
#check Manin.biquad_image_mem
#check Manin.biquad_image_card
#check Manin.biquad_image_top_iff
#check Manin.biquad_three_image
#check Manin.biquad_finite_image
#check Manin.biquad_real_image
#check Manin.biquad_shift_iff
#check Manin.biquad_shift_classes
#check Manin.biquad_half
#check Manin.biquad_circle_two
#check Manin.biquad_normalize_eq_iff
#check Manin.biquad_normalize_invariant
#check Manin.biquad_hom_double
#check Manin.biquad_invariant_card
#check Manin.biquad_invariant_four
#check Manin.biquad_invariant_zero
#check Manin.biquad_detect_iff
#check Manin.biquad_detect_surjective
#check Manin.biquad_classes_two
#check Manin.biquad_pair_primitive
#check Manin.biquad_cyclic_split
#check Manin.biquad_proper_split
#check Manin.biquad_kernel_of_full
#check Manin.biquad_kernel_of_proper
#check Manin.biquad_kernel_card
#check Manin.example_cocycle_kernel
#check Manin.biquad_inflation_fiber
#check Manin.biquad_inflation_descend
#check Manin.biquad_inflation_normalized
#check Manin.biquad_inflation_injective
#check Manin.biquad_permutation_iff
#check Manin.biquad_permutation_split
#check Manin.biquad_circle_lift
#check Manin.biquad_integral_iff
#check Manin.biquad_average_spec
#check Manin.biquad_rational_average
#check Manin.biquad_rational_unique
#check Manin.biquad_primitive_spec
#check Manin.biquad_h_one_iff
#check Manin.biquad_h_one_surjective
#check Manin.biquad_h_one_four
#check Manin.biquad_delta_two
#check Manin.biquad_delta_sub
#check Manin.biquad_delta_principal
#check Manin.biquad_two_of_cast
#check Manin.biquad_two_average_zero
#check Manin.biquad_two_average_normal
#check Manin.biquad_two_average
#check Manin.biquad_delta_cast
#check Manin.biquad_delta_reduce
#check Manin.biquad_shift_delta_iff
#check Manin.biquad_two_reduction
#check Manin.biquad_two_lift
#check Manin.biquad_two_boundary_of_principal
#check Manin.biquad_two_principal_of_boundary
#check Manin.biquad_h_two_test
#check Manin.biquad_h_two_iff
#check Manin.biquad_h_two_surjective
#check Manin.biquad_h_two_classes
#check Manin.biquad_h_two_apply
#check Manin.biquad_h_two_two
#check Manin.biquad_h_two_restrict
#check Manin.biquad_h_two_local_iff
#check Manin.biquad_h_two_kernel_iff
#check Manin.biquad_h_two_kernel_card
#check Manin.biquad_local_split_iff
#check Manin.biquad_localization_iff
#check Manin.biquad_radical_sq
#check Manin.biquad_places_first
#check Manin.biquad_places_second
#check Manin.biquad_arithmetic_kernels
#check Manin.unitaryInfinityIn_continuous
#check Manin.unitaryInfinityOut_real
#check Manin.unitaryInfinityOut_complex
#check Manin.unitaryInfinityOut_continuous
#check Manin.unitaryInfinityIn_finite
#check Manin.unitaryInfinityIn_mixed
#check Manin.unitaryInfinityOut_in
#check Manin.unitaryInfinityIn_out
#check Manin.unitaryAt_continuous
#check Manin.unitaryPlace_injective
#check Manin.unitaryPack_continuous
#check Manin.unitaryAt_pack
#check Manin.unitaryAt_outside
#check Manin.unitaryPack_single
#check Manin.unitaryPack_infinite
#check Manin.unitarySelected_mem
#check Manin.unitarySelected_away
#check Manin.unitaryKernel_compact
#check Manin.unitaryCylinder_open
#check Manin.unitaryFront_continuous
#check Manin.unitaryRead_continuous
#check Manin.unitaryFront_arch
#check Manin.unitaryFront_left
#check Manin.unitaryFront_right
#check Manin.unitaryFront_other
#check Manin.unitaryFront_read
#check Manin.unitaryJoin_continuous
#check Manin.unitaryJoin_arch
#check Manin.unitaryJoin_selected
#check Manin.unitaryJoin_other
#check Manin.unitaryRead_join
#check Manin.unitaryBox_subset
#check Manin.unitaryJoin_left
#check Manin.unitaryJoin_right
#check Manin.unitaryJoin_box
#check Manin.unitaryJoin_omitted
#check Manin.unitaryJoin_additional
#check Manin.unitaryJoin_infinity
#check Manin.unitary_cylinder_coordinates
#check Manin.unitaryAdic_countable
#check Manin.unitaryFinite_countable
#check Manin.unitaryIdele_countable
#check Manin.unitary_real_scaling
#check Manin.unitary_complex_scaling
#check Manin.unitaryLift_val
#check Manin.unitaryLift_ne
#check Manin.unitaryLift_measurable
#check Manin.unitaryRealBorel
#check Manin.unitaryComplexBorel
#check Manin.unitary_real_sigma
#check Manin.unitary_real_transport
#check Manin.unitary_real_integrable_iff
#check Manin.unitary_real_left
#check Manin.unitary_real_mass
#check Manin.unitary_complex_sigma
#check Manin.unitary_complex_transport
#check Manin.unitary_complex_integrable_iff
#check Manin.unitary_complex_left
#check Manin.unitary_complex_mass
#check Manin.unitary_restrict_sigmaFinite
#check Manin.unitary_compare_haar
#check Manin.unitaryIdeleBorelSpace
#check Manin.unitary_local_compact
#check Manin.unitary_tail_probability
#check Manin.unitary_block_mass
#check Manin.unitary_product_mass
#check Manin.unitary_product_invariant
#check Manin.unitary_product_sigma
#check Manin.unitary_cylinder_measure
#check Manin.unitaryTailBorel
#check Manin.unitary_real_countable
#check Manin.unitary_complex_countable
#check Manin.unitary_tail_countable
#check Manin.torus_inverse_factor
#check Manin.torus_order_formulas
#check Manin.unitaryJoin_factors
#check Manin.unitaryInfinity_factors
#check Manin.unitary_real_fubini
#check Manin.unitary_complex_fubini
#check Manin.unitary_infinite_fubini
#check Manin.unitary_block_fubini
#check Manin.unitary_cylinder_transport
#check Manin.unitary_factorization_of_full_zeta
#check Manin.unitary_infinite_L1
#check Manin.unitary_block_L1
#check Manin.tensor_volume_zero
#check Manin.unitary_simultaneous_of_continuation
#check Manin.tensor_windows
#check Manin.unitaryBox_compact_interior
#check Manin.unitaryIdele_locallyCompact
#check Manin.unitaryBox_mass
#check Manin.unitaryHaar_exists_unique
#check Manin.unitaryHaar_cylinders
#check Manin.unitary_test_at_zero
#check Manin.unitary_pure_test
#check Manin.tensor_haar
#check Manin.tensor_data
#check Manin.torus_degree_log
#check Manin.torus_degree_log_prod
#check Manin.torus_degree_coordinate
#check Manin.torusSplit_fst
#check Manin.torusSplit_snd
#check Manin.torusSplit_symm
#check Manin.torusSplit_kernel
#check Manin.torusSplit_section
#check Manin.torusExtend_continuous
#check Manin.torusExtend_apply
#check Manin.torusExtend_kernel
#check Manin.torusExtend_section
#check Manin.torusExtend_unique
#check Manin.torusExtend_ne_one
#check Manin.torusExtend_on_diagonal
#check Manin.torus_norm_sigma
#check Manin.torus_norm_interval
#check Manin.torus_neg_log
#check Manin.torus_neg_log_pi
#check Manin.torus_log_marginal
#check Manin.torus_product_marginal
#check Manin.torus_quotient_scale
#check Manin.torus_marginal_mass
#check Manin.torus_norm_mass
#check Manin.torus_kernel_compact
#check Manin.torus_trace_invariant
#check Manin.torus_trace_fixed
#check Manin.torus_trace_pair_invariant
#check Manin.torus_trace_pair_basis
#check Manin.torus_trace_scale_apply
#check Manin.torus_trace_right_inverse
#check Manin.torusSection_apply
#check Manin.torus_log_cocharacters
#check Manin.torusSection_log
#check Manin.torus_range_eq_kernel
#check Manin.torusDetect_apply
#check Manin.torus_detect_lift
#check Manin.torusDetect_surjective
#check Manin.torusDetect_kernel_card
#check Manin.torus_character_multiplicity
#check Manin.torus_brauer_extension
#check Manin.torus_brauer_sum
#check Manin.torusEvaluation_apply
#check Manin.torusEvaluation_surjective
#check Manin.torusEvaluation_kernel_card
#check Manin.torusEvaluation_sum
#check Manin.torus_trace_expansion
#check Manin.torus_trace_dual_expansion
#check Manin.torus_diagonal_value
#check Manin.torus_diagonal_mem_range
#check Manin.torus_diagonal_character
#check Manin.torusPullback_apply
#check Manin.torusPullback_mem_ker
#check Manin.torusPullback_pow
#check Manin.torusPullback_killed
#check Manin.torusPullback_section
#check Manin.torusRestrict_apply
#check Manin.torusAddExtend_apply
#check Manin.torusRestrict_extend
#check Manin.torusExtend_restrict_pullback
#check Manin.torusPullbackKernelEquiv_apply
#check Manin.torusPullbackKernelEquiv_symm
#check Manin.torus_lattice_retract
#check Manin.torusRetractSum_equivariant
#check Manin.torus_lattice_power
#check Manin.torusBoundaryMap_apply
#check Manin.torusBoundaryCharacter_apply
#check Manin.torusBoundaryCharacter_diagonal
#check Manin.torusBoundary_prod
#check Manin.torusBoundary_mem_ker
#check Manin.torusBoundary_mem_ker_iff
#check Manin.torus_evaluation_criterion
#check Manin.torus_brauer_criterion
#check Manin.torus_orbit_invariant
#check Manin.torus_orbit_exp
#check Manin.torus_boundary_orbit_character
#check Manin.torus_boundary_orbit_exp
#check Manin.torusPrDual_apply
#check Manin.torusPrCoords_apply
#check Manin.torusPr_fst
#check Manin.torusPr_snd
#check Manin.torusPr_symm_apply
#check Manin.torusPr_reconstruct
#check Manin.torusPr_ker
#check Manin.torusPr_ker_reconstruct
#check Manin.torus_index_finite
#check Manin.torus_index_pos
#check Manin.torus_index_dual_injective
#check Manin.torus_index_natAbs
#check Manin.torus_index_det
#check Manin.torus_index_transpose
#check Manin.torus_index_dual_matrix
#check Manin.torus_index_dual
#check Manin.torus_matrix_measure
#check Manin.torus_unimodular_split
#check Manin.torus_picard_volume
#check Manin.torus_jacobian
#check Manin.torus_dual_matrix_apply
#check Manin.torus_dual_unimodular
#check Manin.torus_coordinate_split
#check Manin.torus_coordinate_jacobian
#check Manin.torus_character_orthogonal
#check Manin.torus_orthogonal_integrable
#check Manin.torus_orthogonal_integral
#check Manin.torus_orthogonal
#check Manin.tate_tensor_continuation
#check Manin.unitary_class_module
#check Manin.unitary_class_line
#check Manin.unitary_specialize_tate
#check Manin.tate_volume_zero
#check Manin.tate_windows
#check Manin.unitary_full_group
#check Manin.unitary_voight_residue
#check Manin.unitary_voight_apply
#check Manin.unitary_kato_apply
#check Manin.unitary_simultaneous_of_literature
#check Manin.literature_volume_zero
#check Manin.literature_windows
#check Manin.biquad_boundary_average
#check Manin.biquad_boundary_lift
#check Manin.biquad_boundary_cyclic
#check Manin.biquad_boundary_even
#check Manin.biquad_boundary_split
#check Manin.biquad_boundary_hyperplane
#check Manin.biquad_action_zero
#check Manin.biquad_action_add
#check Manin.biquad_picard_fiber
#check Manin.biquad_pull_bijective
#check Manin.biquad_picard_normal
#check Manin.biquad_picard_lift
#check Manin.biquad_picard_preimage
#check Manin.biquad_picard_exact
#check Manin.biquad_picard_iff
#check Manin.biquad_picard_two_spec
#check Manin.biquad_picard_connect_apply
#check Manin.biquad_picard_bijective
#check Manin.biquad_picard_apply
#check Manin.biquad_picard_two
#check Manin.biquad_index_lift
#check Manin.biquad_index_descend
#check Manin.biquad_index_lift_iff
#check Manin.biquad_connecting_iff
#check Manin.biquad_connecting_surjective
#check Manin.biquad_index
#check Manin.biquad_orbit_fixed
#check Manin.biquad_orbit_expansion
#check Manin.biquad_orbit_image
#check Manin.biquad_orbit_index
#check Manin.biquad_continuous_difference
#check Manin.biquad_continuous_compare
#check Manin.biquad_continuous_split
#check Manin.biquad_inflated_respects
#check Manin.biquad_inflation_mem
#check Manin.biquad_inflation_inj
#check Manin.biquad_inflation_range
#check Manin.biquad_global_equiv_apply
#check Manin.biquad_global_kernel_two
#check Manin.biquad_restriction_zero
#check Manin.biquad_restriction_iff
#check Manin.biquad_vanishing_iff
#check Manin.biquad_vanishing_card
#check Manin.biquad_embedding_continuous
#check Manin.biquad_embedding_restrict
#check Manin.biquad_embedding_sign
#check Manin.biquad_local_restriction
#check Manin.biquadCompletionCharZero
#check Manin.biquad_place_continuous
#check Manin.biquad_place_embedding
#check Manin.biquad_place_image
#check Manin.biquad_rational_surjective
#check Manin.biquad_rational_rows
#check Manin.biquad_global_rows
#check Manin.biquad_evaluation_order
#check Manin.biquad_detection
#check Manin.biquad_table
#check Manin.biquad_brauer_all
#check Manin.biquad_brauer_proper
#check Manin.biquad_on_orbit_fixed
#check Manin.biquad_orbit_map_zero
#check Manin.biquad_orbit_map_injective
#check Manin.biquad_orbit_map_range
#check Manin.biquad_orbit_map_index
#check Manin.biquad_orbit_map_basis
#check Manin.biquad_orbit_volume
#check Manin.biquad_split_preserving
#check Manin.biquad_boundary_volume
#check Manin.biquad_simplex_slice
#check Manin.biquad_simplex_integral
#check Manin.biquad_simplex_volume
#check Manin.biquad_simplex
#check Manin.biquad_slice_chart_map
#check Manin.biquad_slice_anticanonical
#check Manin.biquad_slice_dual
#check Manin.biquad_slice_directions
#check Manin.biquad_alpha_index
#check Manin.biquad_alpha
#check Manin.biquad_alpha_of_sequence
#check Manin.biquad_infinity_differential
#check Manin.biquad_infinity_kaehler
#check Manin.biquad_infinity_det
#check Manin.biquad_infinity_jacobian
#check Manin.biquad_infinity_pole
#check Manin.biquad_infinity_valuation
#check Manin.biquad_toric_log_product
#check Manin.biquad_toric_log_power
#check Manin.biquad_toric_change
#check Manin.biquad_toric_chart
#check Manin.biquad_toric_pole
#check Manin.biquad_toric_parameter
#check Manin.biquad_pairing_order
#check Manin.biquad_group_two
#check Manin.biquad_not_dense
#check Manin.biquad_conclusion
#check Manin.unitary_exceptional_decay
#check Manin.unitary_cheb_decay
#check Manin.unitary_scale_top
#check Manin.unitary_li_bound
#check Manin.unitary_li_linear
#check Manin.unitary_identity_primes
#check Manin.unitary_degree_one_primes
#check Manin.unitary_identity_density
#check Manin.unitary_split_estimate
#check Manin.unitary_exclude_estimate
#check Manin.split_normalization
#check Manin.split_count_nat
#check Manin.nil_chebotarev_apply
#check Manin.unitary_mem_below
#check Manin.unitary_mem_window
#check Manin.unitary_below_mono
#check Manin.unitary_boundary
#check Manin.unitary_below_estimate
#check Manin.unitary_window_ratio
#check Manin.unitary_split_window_ratio
#check Manin.unitary_count_div_top
#check Manin.unitary_error_limit
#check Manin.unitary_reciprocal_limit
#check Manin.unitary_window_mass
#check Manin.unitary_split_window_mass
#check Manin.unitary_mem_dyadic
#check Manin.unitary_dyadic_subset
#check Manin.unitary_dyadic_inner
#check Manin.unitary_dyadic_mass
#check Manin.unitary_centers
#check Manin.unitary_gamma_pos
#check Manin.unitary_last_block
#check Manin.unitary_block_bounds
#check Manin.unitary_block_gap
#check Manin.unitary_block_slots
#check Manin.unitary_block_decay
#check Manin.unitary_round_reciprocal_bound
#check Manin.unitary_round_reciprocal
#check Manin.unitary_round_exp
#check Manin.unitary_round_log_loss
#check Manin.unitary_round_log_loss_small
#check Manin.unitary_slot_bounds
#check Manin.unitary_slot_scale
#check Manin.unitary_slot_gap
#check Manin.unitary_slot_disjoint
#check Manin.unitary_labeled_slots
#check Manin.unitary_slot_power
#check Manin.unitary_last_scale
#check Manin.unitary_slot_mass
#check Manin.unitary_slot_uniform
#check Manin.unitary_split_slot_size
#check Manin.unitary_interval_lower
#check Manin.unitary_twice_uniform
#check Manin.unitary_marked_windows
#check Manin.unitary_cost
#check Manin.unitary_depth_floor
#check Manin.unitary_slot_loss
#check Manin.unitary_slot_base
#check Manin.unitary_split_fiber
#check Manin.unitary_fiber_below
#check Manin.unitary_rational_norm
#check Manin.unitary_base_choice
#check Manin.unitary_artin_class
#check Manin.unitary_distinguished
#check Manin.unitary_marking_primes
#check Manin.unitaryRayDensity_pos
#check Manin.unitary_ray_estimate
#check Manin.unitary_ray_prefix
#check Manin.unitary_ray_uniform
#check Manin.unitary_ray_linear
#check Manin.unitary_ray_class_linear
#check Manin.unitary_mem_ray_box
#check Manin.unitary_ray_multiply_mem
#check Manin.unitary_ray_division
#check Manin.unitary_ray_division_card
#check Manin.unitary_mem_above
#check Manin.unitary_above_card
#check Manin.unitary_local_zeta_inv
#check Manin.unitary_local_zeta_pos
#check Manin.unitary_ray_residue
#check Manin.unitary_interval_subset
#check Manin.unitary_ray_interval
#check Manin.unitary_interval_uniform
#check Manin.unitary_example_diag
#check Manin.unitary_example_bracket
#check Manin.unitary_example_bracket_trace
#check Manin.unitary_example_bracket_range
#check Manin.unitary_example_exp
#check Manin.unitary_example_bch
#check Manin.unitary_example_adjoint
#check Manin.unitary_example_coordinates
#check Manin.unitary_example_exp_conjugate
#check Manin.unitary_example_exp_inverse
#check Manin.unitary_example_exp_commutator
#check Manin.unitary_example_exact
#check Manin.unitary_example_injective
#check Manin.unitary_example_rightInverse
#check Manin.unitary_example_surjective
#check Manin.unitary_example_conjugate
#check Manin.unitary_example_fixed
#check Manin.unitary_example_invariant_maps
#check Manin.unitary_example_coboundary
#check Manin.unitary_example_dual_kernel
#check Manin.unitary_example_dual_pair
#check Manin.unitary_example_weights
#check Manin.unitary_example_class
#check Manin.unitary_example_cocycle
#check Manin.unitary_example_beta
#check Manin.unitary_example_preserving
#check Manin.unitary_example_anticanonical
#check Manin.unitary_example_dual_cone
#check Manin.unitary_example_slice
#check Manin.unitary_example_alpha
#check Manin.unitary_example_trace_pairing
#check Manin.unitary_example_trace_sum
#check Manin.unitary_example_involution
#check Manin.unitary_example_trace_zero
#check Manin.unitary_example_trace_chart
#check Manin.unitary_example_trace_classify
#check Manin.unitary_example_abelian
#check Manin.unitary_example_linearity
#check Manin.unitary_example_hom_trace
#check Manin.unitary_example_polynomial_line
#check Manin.unitary_example_polynomial_nonzero
#check Manin.unitary_example_finrank
#check Manin.unitary_example_polynomial_trace
#check Manin.unitary_example_split_map_tmul
#check Manin.unitary_example_split_surjective
#check Manin.unitary_example_split_tmul
#check Manin.unitary_example_split_trace
#check Manin.unitary_example_split_form
#check Manin.unitary_example_split_coefficients
#check Manin.unitary_example_weight_mul
#check Manin.unitary_example_weight_inverse
#check Manin.unitary_example_diag_mul
#check Manin.unitary_example_affine_comp
#check Manin.unitary_example_hom_identity
#check Manin.unitary_example_hom_comp
#check Manin.unitary_example_affine_scale
#check Manin.unitary_example_hom_transition
#check Manin.unitary_example_hom_scale
#check Manin.unitary_example_hom_add
#check Manin.unitary_example_hom_zero
#check Manin.unitary_example_hom_infinity
#check Manin.unitary_example_hom_open
#check Manin.unitary_example_exp_move
#check Manin.unitary_example_action_matrix
#check Manin.unitary_example_affine_trace
#check Manin.unitary_example_hom_ne_zero
#check Manin.unitary_example_projective_identity
#check Manin.unitary_example_projective_comp
#check Manin.unitary_example_projective_open
#check Manin.unitary_example_open_injective
#check Manin.unitary_example_projective_infinity
#check Manin.unitary_example_open_iff
#check Manin.torus_product_factors
#check Manin.torus_peyre_scale
#check Manin.torus_ordinary_limit
#check Manin.torus_unselected_limit
#check Manin.torus_box_limit
#check Manin.torus_box_bound
#check Manin.continuous_torusWindow
#check Manin.compact_torusWindow
#check Manin.torusWindow_translate
#check Manin.integral_torusWindow
#check Manin.torus_mass_coefficient
#check Manin.torus_mode_coefficient
#check Manin.torus_mode_limit
#check Manin.torus_averaged
#check Manin.torus_common_kernel
#check Manin.torus_bump_coefficient
#check Manin.exists_torus_bump
#check Manin.torus_modes_one
#check Manin.torus_modes_mul
#check Manin.torus_modes_star
#check Manin.torus_modes_separate
#check Manin.torus_modes_dense
#check Manin.exists_torus_mode_approximation
#check Manin.exists_torus_cutoff
#check Manin.torusCutoff_continuous
#check Manin.torusCutoff_measurable
#check Manin.torusCutoff_compact
#check Manin.torusCutoff_norm_le
#check Manin.torusCutoff_add
#check Manin.torusCutoff_smul
#check Manin.torusCutoff_product
#check Manin.torusCutoff_recover
#check Manin.torusCutoff_restrict
#check Manin.exists_torus_single_coefficient
#check Manin.exists_torus_coefficient
#check Manin.torus_cutoff_bound
#check Manin.torus_cutoff_functional
#check Manin.torus_control
#check Manin.torus_approximation
#check Manin.torus_expansion
#check Manin.torus_direction
#check Manin.torus_direction_ray
#check Manin.torus_direction_neBot
#check Manin.torus_direction_neBot_iff
#check Manin.torus_deep_escape
#check Manin.torus_direction_neBot_of_interior
#check Manin.torus_direction_eq_deepFilter
#check Manin.exists_torus_periodization
#check Manin.torus_periodization_integral
#check Manin.exists_torus_unfold
#check Manin.torus_unfold_of_finite
#check Manin.torus_periodize_enorm
#check Manin.torus_unfold
#check Manin.exists_torus_smoothing
#check Manin.torus_smoothed
#check Manin.torus_absolute
#check Manin.torus_majorant
#check Manin.torus_count_unfold
#check Manin.torus_majorant_count
#check Manin.torus_shrink
#check Manin.torus_transport
#check Manin.torus_conjugate
#check Manin.torus_push
#check Manin.torus_transfer_density
#check Manin.torus_transfer
#check Manin.unitary_tuple_norm_pos
#check Manin.unitary_times_norm
#check Manin.unitary_times_inj
#check Manin.unitary_times_exists
#check Manin.unitary_div_volume
#check Manin.unitary_div_top
#check Manin.unitary_population_division
#check Manin.unitary_limit_division
#check Manin.unitary_boxes_card
#check Manin.unitary_boxes_limit
#check Manin.unitary_box_main_pos
#check Manin.unitary_boxes_bound
#check Manin.unitary_volume_pos
#check Manin.unitary_div_bound
#check Manin.unitary_mem_places
#check Manin.unitary_places_card
#check Manin.unitary_place_dvd
#check Manin.unitary_place_norm
#check Manin.unitary_place_norm_dvd_cases
#check Manin.unitary_place_norm_cases
#check Manin.unitary_dvd_tuple_iff
#check Manin.unitary_no_hits
#check Manin.unitary_omitted_not_dvd
#check Manin.unitary_atom_ne
#check Manin.unitary_atom_same
#check Manin.unitary_atom_norm
#check Manin.unitary_atom_dvd
#check Manin.unitary_hits_atom_iff
#check Manin.unitary_hits_atom
#check Manin.unitary_collision_iff
#check Manin.unitary_unique_hit
#check Manin.unitary_places_product
#check Manin.unitary_avoid_limit
#check Manin.unitary_sieve_step
#check Manin.unitary_finite_sieve
#check Manin.unitary_population_mono
#check Manin.unitary_population_cover
#check Manin.unitary_population_or
#check Manin.unitary_prime_bound
#check Manin.unitary_square_bound
#check Manin.unitary_sieve_factor_pos
#check Manin.unitary_sieve_factor_bound
#check Manin.unitary_sieve_product
#check Manin.unitary_sieve_cover
#check Manin.unitary_sieve_limit
#check Manin.unitary_square_tail
#check Manin.unitary_scalar_pos
#check Manin.unitary_scalar
#check Manin.unitary_vary_classes
#check Manin.unitary_scalar_lower
#check Manin.unitary_weight_one
#check Manin.unitary_chebyshev
#check Manin.unitary_log_reciprocal
#check Manin.unitary_log_bound
#check Manin.unitary_prescription_norm
#check Manin.unitary_prescription_dvd
#check Manin.unitary_prescription_free
#check Manin.unitary_prescription
#check Manin.unitary_prescription_population
#check Manin.unitary_residual_bound
#check Manin.unitary_residual_limit
#check Manin.unitary_prime_weight
#check Manin.unitary_log_weight
#check Manin.unitary_marking_linear
#check Manin.unitary_original_top
#check Manin.unitary_div_weights
#check Manin.torus_variation
#check Manin.torus_enlarge
#check Manin.torusBallWeight_nonneg
#check Manin.torus_ball_bound
#check Manin.torus_variation_weight
#check Manin.torus_original_bound
#check Manin.torus_remove
#check Manin.torus_partial_sum
#check Manin.torus_weighted_transfer
#check Manin.torus_average_transport
#check Manin.torus_motion
#check Manin.torus_pair
#check Manin.torus_pair_bound
#check Manin.torus_partial
#check Manin.torus_adelic
#check Manin.translatedAlong_of_toric
#check Manin.boxMass_of_toric_upper
#check Manin.toric_limits
#check Manin.torus_period_bound
#check Manin.torus_smooth_bound
#check Manin.torus_smooth_limit
#check Manin.toric_identity
#check Manin.torus_box_expansion
#check Manin.torus_smooth_of_boxes
#check Manin.torus_partial_of_boxes
#check Manin.relative_torus
#check Manin.unitary_least_slot
#check Manin.unitary_slot_reciprocals
#check Manin.unitary_disjoint_control
#check Manin.unitary_margin_loss
#check Manin.unitary_slot_margins
#check Manin.unitary_endpoint
#check Manin.unitary_endpoint_slot
#check Manin.unitary_endpoint_round
#check Manin.unitary_endpoint_final
#check Manin.unitary_endpoint_vanish
#check Manin.unitary_deletion_bound
#check Manin.unitary_deletion_small
#check Manin.unitary_strip
#check Manin.unitary_strip_product
#check Manin.unitary_strip_relative
#check Manin.unitary_ratio
#check Manin.unitary_ratio_prior
#check Manin.unitary_ratio_bound
#check Manin.unitary_endpoint_volume
#check Manin.unitary_enlarged_subset
#check Manin.unitary_prescription_scale
#check Manin.unitary_enlarged_prescription
#check Manin.unitary_enlarged_bound
#check Manin.unitary_enlarged_card
#check Manin.unitary_enlarged_unused
#check Manin.unitary_grid
#check Manin.unitary_round_error
#check Manin.unitary_grid_admissible
#check Manin.unitary_grid_slots
#check Manin.unitary_scale_of_slot
#check Manin.unitary_scale_bounds
#check Manin.unitary_scale_gap
#check Manin.unitary_scale_cost
#check Manin.unitary_scale_beta
#check Manin.unitary_scale_power
#check Manin.unitary_scale_depth
#check Manin.unitary_scale_decay
#check Manin.unitary_contact_weights
#check Manin.unitary_contact_restrict
#check Manin.unitary_split_contact
#check Manin.unitary_full_contact
#check Manin.relative_degree_unique
#check Manin.relativeFiberEquiv_fst
#check Manin.relativeFiberEquiv_snd
#check Manin.relativeFiberEquiv_symm
#check Manin.relativeFiberAt_apply
#check Manin.relativeFiberAt_symm
#check Manin.relative_weight_on_pair
#check Manin.relative_weight_factor
#check Manin.relative_weight_constant_iff
#check Manin.relative_weight_constant_ne_zero
#check Manin.relative_weight_subtract
#check Manin.relative_correction
#check Manin.relative_center_coeff
#check Manin.relative_center_common
#check Manin.relative_center_pole
#check Manin.relativeQ_ne_zero
#check Manin.relative_differential
#check Manin.relative_variation
#check Manin.relative_fiber_variation
#check Manin.relative_maximum
#check Manin.relative_clear_extra
#check Manin.relative_survive
#check Manin.relative_order_lower
#check Manin.relative_order_obstruction
#check Manin.relative_order_sum
#check Manin.relative_order_sum_unit
#check Manin.relative_order_subring
#check Manin.relative_extend
#check Manin.relativeQ_restrict
#check Manin.relative_detect
#check Manin.relative_select
#check Manin.relative_exact_order
#check Manin.relative_pole
#check Manin.relative_differential_kernel
#check Manin.relative_derivation_of_differential
#check Manin.relative_tangent_leibniz
#check Manin.relative_tangent_one
#check Manin.relative_tangent_detect
#check Manin.relative_tangent_separation
#check Manin.relative_etale_derivation
#check Manin.relative_derivation_transport
#check Manin.relative_partial
#check Manin.relative_partial_of_top
#check Manin.relative_finite_derivation
#check Manin.relative_finite_differential
#check Manin.relative_finite_over_basis
#check Manin.relative_field_kernel
#check Manin.relative_open_one
#check Manin.relative_open_detect
#check Manin.relative_smooth_pole
#check Manin.relative_signed_degree
#check Manin.relative_order_drop
#check Manin.relative_leading_residue
#check Manin.relative_drop_from_forms
#check Manin.relative_character_pole
#check Manin.relative_regular_iff_range
#check Manin.relative_regular_pow
#check Manin.relative_regular_correction
#check Manin.relative_survive_local
#check Manin.unitary_example_trace_weights
#check Manin.unitary_example_leading_nonzero
#check Manin.unitary_example_rescale
#check Manin.unitary_example_pole
#check Manin.unitary_example_punctured_card
#check Manin.unitary_example_level
#check Manin.unitary_example_fraction
#check Manin.unitary_example_order_parameter
#check Manin.unitary_example_order_trace
#check Manin.unitary_example_order_dvr
#check Manin.unitary_example_tangent_nonzero
#check Manin.unitary_example_chart_order
#check Manin.unitary_example_normal_scale
#check Manin.unitary_example_normal_leading
#check Manin.unitary_example_fiber_polynomial
#check Manin.unitary_example_fiber_partial
#check Manin.unitary_example_fiber_regular
#check Manin.unitary_example_initial
#check Manin.relative_slice_preimage
#check Manin.relative_slice_compact_open
#check Manin.relative_slice_locally_constant
#check Manin.relative_slice_partition
#check Manin.exists_relative_tube_labels
#check Manin.relative_slice_raw
#check Manin.relative_fixed_mass
#check Manin.relative_bad_dim_zero
#check Manin.relative_bad_count
#check Manin.relative_bad_fraction
#check Manin.relative_bad_card
#check Manin.relative_exponent_cast
#check Manin.relative_exponent_injOn
#check Manin.relative_polynomial_ne_zero
#check Manin.relative_polynomial_degree
#check Manin.relative_multiplier_ne_zero
#check Manin.relative_polynomial_eval
#check Manin.relative_laurent_zero
#check Manin.relative_laurent_fraction
#check Manin.relative_clopen_ext
#check Manin.relative_fixed_haar
#check Manin.relative_units_card
#check Manin.relative_torus_card
#check Manin.relative_good_card
#check Manin.relative_mass
#check Manin.relative_split_divergence
#check Manin.relative_chord
#check Manin.relative_moment_off_diagonal
#check Manin.relative_moment
#check Manin.relative_direction
#check Manin.relative_mean_bound
#check Manin.relative_group_fibers
#check Manin.relative_fibers_sum
#check Manin.relative_tube_integral
#check Manin.relative_weighted
#check Manin.relative_residue_value
#check Manin.relative_residue_coset
#check Manin.relative_residue_phase
#check Manin.relative_event_level
#check Manin.relative_coset
#check Manin.relative_critical
#check Manin.relative_shift
#check Manin.relative_two_estimates
#check Manin.relative_cover_count
#check Manin.relative_chart_fraction
#check Manin.relative_level_fraction
#check Manin.relative_counts
#check Manin.relative_product_marginal
#check Manin.relative_fixed_project
#check Manin.relative_fixed_product
#check Manin.exists_relative_operator
#check Manin.sliceAt_of_relative
#check Manin.relative_layer_square
#check Manin.relative_rate
#check Manin.relative_square
#check Manin.relative_phases
#check Manin.relative_rectangle_mem
#check Manin.relative_indicator_nonneg
#check Manin.relative_indicator_slice
#check Manin.relative_rectangle_preimage
#check Manin.relative_indicator_measurable
#check Manin.relative_indicator_density
#check Manin.relative_indicator_window
#check Manin.relative_indicator_finite
#check Manin.relative_rectangle_pi
#check Manin.relative_rectangle_measurable
#check Manin.relative_rectangle_mass
#check Manin.relative_rectangle_pos
#check Manin.relative_rectangle_outside
#check Manin.relative_rectangle_cond
#check Manin.relative_rectangle_restrict
#check Manin.relative_rectangle_scale
#check Manin.relative_scalar
#check Manin.relative_count_integral
#check Manin.relative_fubini
#check Manin.relative_window
#check Manin.relative_sum
#check Manin.relative_product_sum
#check Manin.relative_profile_replace
#check Manin.relative_profile_locally_constant
#check Manin.relative_clopen_support
#check Manin.relative_decompose
#check Manin.relative_average
#check Manin.relative_join
#check Manin.relative_application
#check Manin.relative_brauer
#check Manin.relative_cells_square
#check Manin.relative_restricted_slice
#check Manin.relative_central_phase
#check Manin.relative_integrable_recovery
#check Manin.relative_window_integrable
#check Manin.relative_complex
#check Manin.relative_boxes
#check Manin.relative_limit
#check Manin.translatedAlong_of_relative_uniform
#check Manin.relative_uniform_of_quotient
#check Manin.translatedAlong_of_relative_weak
#check Manin.relative_mixed_invariant
#check Manin.relative_mixed_translate
#check Manin.relative_mixed_domain
#check Manin.relative_mixed_normalization
#check Manin.relative_pairing
#check Manin.relative_density
#check Manin.relative_group_integral
#check Manin.relative_counting
#check Manin.relative_deep
#check Manin.relative_end
#check Manin.relative_end_shift
#check Manin.relative_mixed_conjugate
#check Manin.relative_mixed_quotient
#check Manin.relativeMixedLattice_apply
#check Manin.relative_mixed_discrete
#check Manin.relative_mixed_countable
#check Manin.relative_mixed_closed
#check Manin.relative_ratios_at_points
#check Manin.relative_metric_ratios
#check Manin.relative_orbit_continuous
#check Manin.relative_action
#check Manin.relative_groupHeight
#check Manin.relative_groupHeight_chart
#check Manin.relative_mixed_finite
#check Manin.relative_mixed_positive
#check Manin.relative_mixed_haar
#check Manin.relative_mixed_actions
#check Manin.relative_unfold
#check Manin.relative_criterion
#check Manin.mem_bigCritical
#check Manin.bigSlack_zero_iff
#check Manin.big_ratio_le
#check Manin.bigA_pos
#check Manin.bigCritical_nonempty
#check Manin.bigB_pos
#check Manin.big_effective_iff
#check Manin.big_threshold
#check Manin.bigSlack_nonneg
#check Manin.bigSlack_pos
#check Manin.big_ratio_lt
#check Manin.big_uniform_gap
#check Manin.big_allowance_iff
#check Manin.bigFace_convex
#check Manin.bigFace_extreme
#check Manin.bigFace_zero
#check Manin.bigFace_least
#check Manin.bigCriticalRestriction_surjective
#check Manin.bigFace_span
#check Manin.bigFace_codimension
#check Manin.big_stabilizer_iff
#check Manin.big_stabilizer_anti
#check Manin.big_stage_sup
#check Manin.big_stage_exhaust
#check Manin.big_stage_minimal
#check Manin.big_stabilizer_minimal
#check Manin.big_stabilization
#check Manin.big_projection_eq
#check Manin.big_projection_mul
#check Manin.big_section
#check Manin.big_factor_mul
#check Manin.big_fiber_translate
#check Manin.big_stabilizer_fiber
#check Manin.big_quotient_descent
#check Manin.big_quotient_regular
#check Manin.big_stabilizer_ne_bot
#check Manin.big_stabilizer_top
#check Manin.big_sharp_mul
#check Manin.big_sharp_not_mem
#check Manin.big_sharp_pole
#check Manin.mem_bigOther
#check Manin.big_projection_apply
#check Manin.big_projection_axis
#check Manin.big_projection_height
#check Manin.big_projection_mono
#check Manin.big_projection_nonneg
#check Manin.big_projection_lower
#check Manin.big_gain_pos
#check Manin.big_gain_zero
#check Manin.continuous_bigGain
#check Manin.big_gain_product
#check Manin.big_gain_height
#check Manin.big_gain_le_one
#check Manin.big_gain_axis
#check Manin.big_gain_critical
#check Manin.big_critical_contact
#check Manin.big_gain_log
#check Manin.big_gain_uniform
#check Manin.big_fiber_summable
#check Manin.big_fiber_limit
#check Manin.big_count_partition
#check Manin.big_count_subset
#check Manin.big_count_tight
#check Manin.big_count
#check Manin.big_packing
#check Manin.big_count_truncate
#check Manin.big_escape
#check Manin.big_translate_mass
#check Manin.big_escape_bound
#check Manin.big_scale_pos
#check Manin.big_scale_mul
#check Manin.big_volume_mul
#check Manin.big_tail_scale
#check Manin.big_count_asymptotic
#check Manin.big_volume_upper
#check Manin.big_volume_ratio
#check Manin.big_volume_delete
#check Manin.big_product_tail
#check Manin.big_union_bound
#check Manin.big_union_split
#check Manin.big_projected_tight_of_boxes
#check Manin.big_compact_box
#check Manin.big_projected_tight
#check Manin.big_place_ball
#check Manin.big_place_bound
#check Manin.big_adelic_tight
#check Manin.big_local_bump
#check Manin.big_bump_capture
#check Manin.big_conditional_complement
#check Manin.big_local_tight
#check Manin.big_local_tight_of_integrals
#check Manin.big_application
#check Manin.big_orthant_base_preserving
#check Manin.big_orthant_height
#check Manin.big_orthant_scale_map
#check Manin.big_orthant_map
#check Manin.big_orthant_unit
#check Manin.big_simplex_mass
#check Manin.big_simplex_dual
#check Manin.big_simplex_height
#check Manin.big_simplex_directions
#check Manin.big_simplex
#check Manin.big_simplex_of_generators
#check Manin.big_euler_factor_eq
#check Manin.big_euler_archimedean
#check Manin.big_euler_modify
#check Manin.big_euler_product
#check Manin.big_euler_tested
#check Manin.big_euler_ratio
#check Manin.big_constant_eq_leading
#check Manin.big_constant_simplex
#check Manin.big_volume_constant
#check Manin.big_prefactor_pos
#check Manin.big_constant_pos
#check Manin.big_constant_tested
#check Manin.big_constant_comparison
#check Manin.big_local_ratio
#check Manin.big_slab_mass
#check Manin.big_slab_tail
#check Manin.big_slab_finite
#check Manin.big_slab_transfer
#check Manin.big_vague_interval
#check Manin.big_angular_interval
#check Manin.big_angular_limit
#check Manin.big_height_finite
#check Manin.big_height_limit
#check Manin.big_volume_asymptotic
#check Manin.big_volume_simplex
#check Manin.big_test_slabs
#check Manin.big_test_mass
#check Manin.big_test_angular
#check Manin.big_test_height_limit
#check Manin.big_test_limit
#check Manin.big_product_test_limit
#check Manin.big_compact_test_limit
#check Manin.big_nonneg_products_one
#check Manin.big_nonneg_products_mul
#check Manin.big_nonneg_products_star
#check Manin.big_nonneg_algebra_span
#check Manin.big_nonneg_separates_points
#check Manin.big_dense_nonneg_products
#check Manin.big_scalar_stage_of_products
#check Manin.big_scalar_stage_of_balls
#check Manin.big_stage_of_angular
#check Manin.big_tube_rect
#check Manin.big_tube_mass
#check Manin.big_tube_push
#check Manin.big_tube_sharp
#check Manin.big_volume_eventually_pos
#check Manin.big_rescale_test
#check Manin.big_sandwich
#check Manin.big_height_sandwich
#check Manin.big_weight_sandwich
#check Manin.big_shift_integrable
#check Manin.big_smoothed_bound
#check Manin.big_smoothed_limit
#check Manin.big_remove_bump
#check Manin.big_filter_lower
#check Manin.big_remove
#check Manin.big_unfold_indicator
#check Manin.big_unfold_ball
#check Manin.big_rational_test
#check Manin.big_exp_compare
#check Manin.big_shift_windows
#check Manin.big_shift_distortion
#check Manin.big_height_continuous
#check Manin.big_local_continuous
#check Manin.big_local_variation
#check Manin.big_fixed_test
#check Manin.big_fixed_count
#check Manin.big_fixed_remove
#check Manin.big_coordinate_integral
#check Manin.big_mean_of_stages
#check Manin.big_mean_of_balls
#check Manin.big_period_quotient
#check Manin.big_period_of_mean
#check Manin.big_rational_of_mean
#check Manin.big_critical_card
#check Manin.big_coefficient_volume
#check Manin.big_coefficient_ratio
#check Manin.big_coefficient_test
#check Manin.big_explicit
#check Manin.big_weighted_le
#check Manin.big_weighted_finite
#check Manin.big_weighted_cell
#check Manin.big_weighted_height
#check Manin.big_retain_injective
#check Manin.big_retain_contact
#check Manin.big_retain_mass
#check Manin.big_retain_weight
#check Manin.big_retain_cover
#check Manin.localEstimate_of_cells_eps
#check Manin.big_cell_errors
#check Manin.big_cell_mass_bound
#check Manin.big_discard_cell
#check Manin.big_discard_bound
#check Manin.big_critical_mass
#check Manin.big_reweight_map
#check Manin.big_vector_disintegrate
#check Manin.big_weighted_projection
#check Manin.measurable_bigHeightDensity
#check Manin.big_height_disintegrate
#check Manin.big_compare_finite
#check Manin.big_box_one
#check Manin.big_compare_set
#check Manin.big_partition_compare
#check Manin.big_local_estimate
#check Manin.big_base_density
#check Manin.big_base_weighted
#check Manin.big_base_rectangle
#check Manin.big_base_reference
#check Manin.big_base_map
#check Manin.measurable_bigFiberVector
#check Manin.big_fiber_reference
#check Manin.big_base_estimate
#check Manin.big_local_comparison
#check Manin.big_orthant_bound
#check Manin.big_grid_weight
#check Manin.big_slab_of_boxes
#check Manin.big_ray_closed
#check Manin.big_ray_frontier
#check Manin.big_ray_positive
#check Manin.big_ray_tendsto
#check Manin.big_ray_outside
#check Manin.big_ray_ae
#check Manin.big_ray_norm_integral
#check Manin.big_ray_bound
#check Manin.big_ray_zero
#check Manin.big_ray_support
#check Manin.big_sigmaFinite_of_boxes
#check Manin.big_ray_integrable
#check Manin.big_ray_fubini
#check Manin.big_transverse
#check Manin.big_log_angular
#check Manin.big_log_plain
#check Manin.big_box_volume
#check Manin.big_box_test
#check Manin.big_index_volume
#check Manin.big_index_integral
#check Manin.big_index_boxes
#check Manin.big_index_translated
#check Manin.big_index_contact
#check Manin.big_local_estimate_reindex
#check Manin.big_index_height
#check Manin.big_index_product
#check Manin.big_projected_test
#check Manin.big_projected_input
#check Manin.big_integral_hp
#check Manin.big_integral_ha
#check Manin.big_integral_reindex
#check Manin.big_integral_full
#check Manin.big_integral_group
#check Manin.big_integral_fiber
#check Manin.big_euler_summable
#check Manin.big_base_weight_mass
#check Manin.big_euler_local
#check Manin.big_real_product
#check Manin.big_field_zeta_pos
#check Manin.big_field_tests
#check Manin.big_field_plain
#check Manin.big_adelic_input
#check Manin.big_adelic_test
#check Manin.big_integrable_fibers
#check Manin.big_exceptional_of_integrable
#check Manin.big_exceptional_group
#check Manin.big_exceptional_fiber
#check Manin.big_exceptional_of_ratios
#check Manin.big_exceptional_coordinates
#check Manin.big_exceptional_projection
#check Manin.big_prefix_meas
#check Manin.big_stage_meas
#check Manin.big_prefix_restrict
#check Manin.big_prefix_unique
#check Manin.big_map_density
#check Manin.big_pi_integral
#check Manin.big_pi_density
#check Manin.big_stage_product
#check Manin.big_stage_measurable
#check Manin.big_tilted_prefix
#check Manin.big_restricted_density
#check Manin.big_density_map
#check Manin.big_haar_box_sigmaFinite
#check Manin.big_haar_box
#check Manin.big_haar_box_pi
#check Manin.big_initial_meas
#check Manin.big_initial_invariant
#check Manin.big_haar_prefix
#check Manin.big_local_power_exp
#check Manin.big_local_power_sum
#check Manin.big_local_power_add
#check Manin.big_power_product
#check Manin.big_projected_sum
#check Manin.big_local_power_meas
#check Manin.big_raw_tilt
#check Manin.big_one_point_embedding
#check Manin.big_extend_zero
#check Manin.big_compact_of_products
#check Manin.big_weak_cutoff
#check Manin.big_weak_of_compact
#check Manin.big_weak_product
#check Manin.big_weak_balls
#check Manin.big_weak_places
#check Manin.big_weak_volume
#check Manin.big_support
#check Manin.big_raw_block
#check Manin.big_volume_law
#check Manin.big_place_zeta_pos
#check Manin.big_place_zeta
#check Manin.big_places_support
#check Manin.big_places_block
#check Manin.big_places_of_cofinal
#check Manin.big_places
#check Manin.big_compact_moments
#check Manin.big_scalar_of_marginals
#check Manin.big_cond_density
#check Manin.big_slice_of_tube
#check Manin.big_ball_phases_of_split
#check Manin.big_ball_phase_of_tubes
#check Manin.big_ball_mean
#check Manin.big_rational_of_blocks
#check Manin.unitary_beta_range
#print axioms Manin.unitary_beta_range
#check Manin.unitary_fixed_choice
#print axioms Manin.unitary_fixed_choice
#check Manin.unitary_fixed_grid
#print axioms Manin.unitary_fixed_grid
#check Manin.unitary_marked_rounds
#print axioms Manin.unitary_marked_rounds
#check Manin.unitary_list_scales
#print axioms Manin.unitary_list_scales
#check Manin.unitary_list_full
#print axioms Manin.unitary_list_full
#check Manin.unitary_list_gap
#print axioms Manin.unitary_list_gap
#check Manin.unitary_list_modulus
#print axioms Manin.unitary_list_modulus
#check Manin.unitary_list_upper
#print axioms Manin.unitary_list_upper
#check Manin.unitary_list_cost
#print axioms Manin.unitary_list_cost
#check Manin.unitary_list_position_gap
#print axioms Manin.unitary_list_position_gap
#check Manin.unitary_list_discard
#print axioms Manin.unitary_list_discard
#check Manin.UnitaryMeshBlock.fullScale
#print axioms Manin.UnitaryMeshBlock.fullScale
#check Manin.unitary_mesh_block
#print axioms Manin.unitary_mesh_block
#check Manin.unitary_mesh_subset
#print axioms Manin.unitary_mesh_subset
#check Manin.unitary_mesh_lower
#print axioms Manin.unitary_mesh_lower
#check Manin.unitary_mesh_cap
#print axioms Manin.unitary_mesh_cap
#check Manin.unitary_mesh_contact
#print axioms Manin.unitary_mesh_contact
#check Manin.unitary_frame_scale
#print axioms Manin.unitary_frame_scale
#check Manin.unitary_list_mesh
#print axioms Manin.unitary_list_mesh
#check Manin.unitary_final_mesh
#print axioms Manin.unitary_final_mesh
#check Manin.big_sharp_law
#check Manin.big_sharp_critical
#check Manin.big_sharp_transfer
#check Manin.big_sharp_shell
#check Manin.big_tube_of_sharp_chart
#check Manin.big_sharp_total_mass
#check Manin.big_sharp_mass_of_localEstimate
#check Manin.big_split_of_sharp_family
#check Manin.big_split_of_sharp_primes
#check Manin.big_weighted_base
#check Manin.big_normalized_base
#check Manin.big_fiber_density
#check Manin.big_integral_continuous_of_relative
#check Manin.big_fiber_continuous_of_law
#check Manin.big_fiber_continuous
#check Manin.big_projection_law
#check Manin.big_projected_marginal
#check Manin.big_tail_integral
#check Manin.big_tail_weights
#check Manin.big_projected_count
#check Manin.big_window_count
#check Manin.big_window_point_injective
#check Manin.big_window_projection_point
#check Manin.big_window_cover
#check Manin.big_window_keep_nonempty
#check Manin.big_window_count_of_cosets
#check Manin.big_window_limit_of_cosets
#check Manin.big_ordinary_class
#check Manin.big_residue_pos
#check Manin.big_arithmetic_lower
#check Manin.big_arithmetic_blocks
#check Manin.big_arithmetic_volume
#check Manin.big_arithmetic_count
#check Manin.big_pack_disjoint
#check Manin.big_pack_open
#check Manin.big_windows_of_finite
#check Manin.big_finite_balls_of_packing
#check Manin.big_finite_balls
#check Manin.big_conjugate_mul
#check Manin.big_conjugate_ratios
#check Manin.big_conjugate_metric
#check Manin.big_conjugate_orbit
#check Manin.big_closure_compact
#check Manin.big_closure_open
#check Manin.big_conjugate_open
#check Manin.big_closure_action
#check Manin.big_conjugate_action
#check Manin.big_closure_delete
#check Manin.big_closure_delete_weighted
#check Manin.big_single_factor
#check Manin.big_delete_product
#check Manin.big_sigmaFinite_of_prefix
#check Manin.big_prefix_height
#check Manin.big_prefix_sigmaFinite
#check Manin.big_prefix_sFinite
#check Manin.big_delete_coordinate
#check Manin.big_delete_at
#check Manin.big_deleted_height
#check Manin.big_deleted_place
#print axioms Manin.big_deleted_place
#check Manin.big_arithmetic_rational
#check Manin.big_arithmetic_mass
#check Manin.big_split_of_sharp_charts
#check Manin.big_split_of_sharp_places
#check Manin.big_delete_apply
#check Manin.big_pack_coset_finite
#check Manin.big_pack_open_windows
#check Manin.big_pack_apply
#check Manin.big_section_finite
#check Manin.big_counting
#check Manin.schubert_affine_open
#check Manin.schubert_principal_chart
#check Manin.schubert_open_scalar_point
#check Manin.schubert_affine_inter
#check Manin.schubert_height_image
#check Manin.schubert_count
#check Manin.schubert_weyl
#check Manin.schubert_cell_injective
#check Manin.schubert_cell_range
#check Manin.schubert_word_telescope
#check Manin.schubert_transition
#check Manin.schubert_product_invariant
#check Manin.schubert_word_map
#check Manin.schubert_boundary_mk
#check Manin.schubert_coset_right_one
#check Manin.schubert_coset_right_mul
#check Manin.schubert_last_product
#check Manin.schubert_word_right_one
#check Manin.schubert_word_right_mul
#check Manin.schubert_word_equivariant
#check Manin.schubert_boundary_right
#check Manin.schubert_pairing
#check Manin.schubert_word_reverse
#check Manin.schubert_beta_root
#check Manin.schubert_beta_coroot
#check Manin.schubert_inverse_pairing
#check Manin.schubert_prefix_pairing
#check Manin.schubert_reflection_step
#check Manin.schubert_weight_zero
#check Manin.schubert_string
#check Manin.schubert_transverse
#check Manin.schubert_order
#check Manin.schubert_coefficients
#check Manin.schubert_gamma
#check Manin.schubert_anderson
#check Manin.schubert_refine_at
#check Manin.schubert_refine
#check Manin.schubert_refine_matrix
#check Manin.schubert_critical_equiv_val
#check Manin.schubert_common_critical
#check Manin.schubert_coefficient
#check Manin.schubert_bigA
#check Manin.schubert_critical_iff
#check Manin.schubert_bigB
#check Manin.schubert_descent
#check Manin.schubert_cell_count
#check Manin.schubert_relative_count
#check Manin.hom_orbit_fiber
#check Manin.hom_fiber_iff
#check Manin.hom_has_lift
#check Manin.hom_period_descends
#check Manin.hom_period_coset
#check Manin.hom_period_translate
#check Manin.hom_period_eq
#check Manin.hom_lperiod_eq
#check Manin.hom_period_integrable_iff
#check Manin.hom_period_bounded
#check Manin.hom_character_shift
#check Manin.hom_character_map
#check Manin.hom_density_cancel
#check Manin.hom_density_shift
#check Manin.hom_unfold_nonneg
#check Manin.hom_unfold_integral
#check Manin.hom_apply_nonneg
#check Manin.hom_apply_integral
#check Manin.unitary_mark_place_choice
#print axioms Manin.unitary_mark_place_choice
#check Manin.unitary_mark_fixed
#print axioms Manin.unitary_mark_fixed
#check Manin.unitary_mark_injective
#print axioms Manin.unitary_mark_injective
#check Manin.unitary_mem_mark_primes
#print axioms Manin.unitary_mem_mark_primes
#check Manin.unitary_mark_primes_card
#print axioms Manin.unitary_mark_primes_card
#check Manin.unitary_mark_mass
#print axioms Manin.unitary_mark_mass
#check Manin.unitary_mark_eligible
#print axioms Manin.unitary_mark_eligible
#check Manin.unitary_mark_linear
#print axioms Manin.unitary_mark_linear
#check Manin.unitary_mark_place_at
#print axioms Manin.unitary_mark_place_at
#check Manin.unitary_mark_scale
#print axioms Manin.unitary_mark_scale
#check Manin.unitary_mark_hits
#print axioms Manin.unitary_mark_hits
#check Manin.unitary_mark_m_pos
#print axioms Manin.unitary_mark_m_pos
#check Manin.unitary_mem_mark_choices
#print axioms Manin.unitary_mem_mark_choices
#check Manin.unitary_mark_choices_card
#print axioms Manin.unitary_mark_choices_card
#check Manin.unitary_marked_nonneg
#print axioms Manin.unitary_marked_nonneg
#check Manin.unitary_marked_forget
#print axioms Manin.unitary_marked_forget
#check Manin.unitary_marked_empty
#print axioms Manin.unitary_marked_empty
#check Manin.unitary_mark_test_collision
#print axioms Manin.unitary_mark_test_collision
#check Manin.unitary_mark_divisor_norm
#print axioms Manin.unitary_mark_divisor_norm
#check Manin.unitary_mark_reinsert
#print axioms Manin.unitary_mark_reinsert
#check Manin.unitary_marked_reinsert
#print axioms Manin.unitary_marked_reinsert
#check Manin.unitary_mem_mark_pair_primes
#print axioms Manin.unitary_mem_mark_pair_primes
#check Manin.unitary_mark_pair_eligible
#print axioms Manin.unitary_mark_pair_eligible
#check Manin.unitary_mark_pair_linear
#print axioms Manin.unitary_mark_pair_linear
#check Manin.unitary_mark_pair_place_at
#print axioms Manin.unitary_mark_pair_place_at
#check Manin.unitary_mark_pair_hits
#print axioms Manin.unitary_mark_pair_hits
#check Manin.unitary_mark_first_moment
#print axioms Manin.unitary_mark_first_moment
#check Manin.unitary_mark_second_moment
#print axioms Manin.unitary_mark_second_moment
#check Manin.unitary_mark_first_reciprocal
#print axioms Manin.unitary_mark_first_reciprocal
#check Manin.unitary_mark_pair_reciprocal
#print axioms Manin.unitary_mark_pair_reciprocal
#check Manin.unitary_mark_pair_inner
#print axioms Manin.unitary_mark_pair_inner
#check Manin.unitary_mark_second_reciprocal
#print axioms Manin.unitary_mark_second_reciprocal
#check Manin.unitary_mark_pair_weights
#print axioms Manin.unitary_mark_pair_weights
#check Manin.unitary_mark_prior_division
#print axioms Manin.unitary_mark_prior_division
#check Manin.unitary_mark_prior_test
#print axioms Manin.unitary_mark_prior_test
#check Manin.unitary_mark_probability_nonneg
#print axioms Manin.unitary_mark_probability_nonneg
#check Manin.unitary_mark_probability
#print axioms Manin.unitary_mark_probability
#check Manin.unitary_mark_probability_sum
#print axioms Manin.unitary_mark_probability_sum
#check Manin.unitary_mark_fixed_exact
#print axioms Manin.unitary_mark_fixed_exact
#check Manin.unitary_mark_divided_bound
#print axioms Manin.unitary_mark_divided_bound
#check Manin.unitary_mark_fixed_error
#print axioms Manin.unitary_mark_fixed_error
#check Manin.unitary_mark_forget_error
#print axioms Manin.unitary_mark_forget_error
#check Manin.unitary_mark_fixed_unmarked
#print axioms Manin.unitary_mark_fixed_unmarked
#check Manin.unitary_mark_ratio_uniform
#print axioms Manin.unitary_mark_ratio_uniform
#check Manin.unitary_mark_fixed_uniform
#print axioms Manin.unitary_mark_fixed_uniform
#check Manin.unitary_mark_fixed_limit
#print axioms Manin.unitary_mark_fixed_limit
#check Manin.unitary_mark_pair_mass
#print axioms Manin.unitary_mark_pair_mass
#check Manin.unitary_mark_diagonal_primes
#print axioms Manin.unitary_mark_diagonal_primes
#check Manin.unitary_mark_L1_sq
#print axioms Manin.unitary_mark_L1_sq
#check Manin.unitary_mark_weight_uniform
#print axioms Manin.unitary_mark_weight_uniform
#check Manin.unitary_mark_moments_uniform
#print axioms Manin.unitary_mark_moments_uniform
#check Manin.unitary_mark_grid_loss
#print axioms Manin.unitary_mark_grid_loss
#check Manin.unitary_mark_grid_margins
#print axioms Manin.unitary_mark_grid_margins
#check Manin.unitary_mark_grid_limits
#print axioms Manin.unitary_mark_grid_limits
#check Manin.unitary_mark_moments_limit
#print axioms Manin.unitary_mark_moments_limit
#check Manin.unitary_mark_fixed_moments
#print axioms Manin.unitary_mark_fixed_moments
#check Manin.unitary_mark_mesh_exists
#print axioms Manin.unitary_mark_mesh_exists
#check Manin.unitary_mark_cell_bounds
#print axioms Manin.unitary_mark_cell_bounds
#check Manin.unitary_mark_mesh_slots
#print axioms Manin.unitary_mark_mesh_slots
#check Manin.unitary_mark_mesh_reinsert
#print axioms Manin.unitary_mark_mesh_reinsert
#check Manin.unitary_mark_mesh_scale_eq
#print axioms Manin.unitary_mark_mesh_scale_eq
#check Manin.unitary_mark_mesh_scale
#print axioms Manin.unitary_mark_mesh_scale
#check Manin.unitary_mark_mesh_strip
#print axioms Manin.unitary_mark_mesh_strip
#check Manin.unitary_mark_mesh_uniform
#print axioms Manin.unitary_mark_mesh_uniform
#check Manin.unitary_mark_mesh_law
#print axioms Manin.unitary_mark_mesh_law
#check Manin.unitary_mark_mesh_marked
#print axioms Manin.unitary_mark_mesh_marked
#check Manin.unitary_mark_mesh_limit
#print axioms Manin.unitary_mark_mesh_limit
#check Manin.unitary_hit_weight_sum
#print axioms Manin.unitary_hit_weight_sum
#check Manin.unitary_hit_forget
#print axioms Manin.unitary_hit_forget
#check Manin.unitary_hit_test_times
#print axioms Manin.unitary_hit_test_times
#check Manin.unitary_hit_marked_bound
#print axioms Manin.unitary_hit_marked_bound
#check Manin.unitary_used_empty
#print axioms Manin.unitary_used_empty
#check Manin.unitary_hit_ratio_bound
#print axioms Manin.unitary_hit_ratio_bound
#check Manin.unitary_hit_domination
#print axioms Manin.unitary_hit_domination
#check Manin.unitary_mark_endpoint_bounds
#print axioms Manin.unitary_mark_endpoint_bounds
#check Manin.unitary_mark_endpoint_eq
#print axioms Manin.unitary_mark_endpoint_eq
#check Manin.unitary_mark_mesh_endpoint
#print axioms Manin.unitary_mark_mesh_endpoint
#check Manin.unitary_block_mass_eq
#print axioms Manin.unitary_block_mass_eq
#check Manin.unitary_mem_block_choices
#print axioms Manin.unitary_mem_block_choices
#check Manin.unitary_mark_block_mem
#print axioms Manin.unitary_mark_block_mem
#check Manin.unitary_block_pos
#print axioms Manin.unitary_block_pos
#check Manin.unitary_block_contact
#print axioms Manin.unitary_block_contact
#check Manin.unitary_block_probability_sum
#print axioms Manin.unitary_block_probability_sum
#check Manin.unitary_block_probability
#print axioms Manin.unitary_block_probability
#check Manin.unitary_block_sum
#print axioms Manin.unitary_block_sum
#check Manin.unitary_block_share_sum
#print axioms Manin.unitary_block_share_sum
#check Manin.unitary_enlarged_average_eq
#print axioms Manin.unitary_enlarged_average_eq
#check Manin.unitary_enlarged_average_one
#print axioms Manin.unitary_enlarged_average_one
#check Manin.unitary_enlarged_measure_nonneg
#print axioms Manin.unitary_enlarged_measure_nonneg
#check Manin.unitary_enlarged_measure_bound
#print axioms Manin.unitary_enlarged_measure_bound
#check Manin.unitary_enlarged_test_collision
#print axioms Manin.unitary_enlarged_test_collision
#check Manin.unitary_enlarged_test_bound
#print axioms Manin.unitary_enlarged_test_bound
#check Manin.unitary_hit_enlarged_domination
#print axioms Manin.unitary_hit_enlarged_domination
#check Manin.unitary_enlarged_local_one
#print axioms Manin.unitary_enlarged_local_one
#check Manin.unitary_enlarged_local_average_eq
#print axioms Manin.unitary_enlarged_local_average_eq
#check Manin.unitary_hit_enlarged_local
#print axioms Manin.unitary_hit_enlarged_local
#check Manin.unitary_marking_place
#print axioms Manin.unitary_marking_place
#check Manin.unitary_marking_atom
#print axioms Manin.unitary_marking_atom
#check Manin.unitary_mark_coherent
#print axioms Manin.unitary_mark_coherent
#check Manin.unitary_mark_coherent_at
#print axioms Manin.unitary_mark_coherent_at
#check Manin.unitary_marked_partial
#print axioms Manin.unitary_marked_partial
#check Manin.unitary_unused_hits
#print axioms Manin.unitary_unused_hits
#check Manin.unitary_unused_density
#print axioms Manin.unitary_unused_density
#check Manin.unitary_marked_partial_reinsert
#print axioms Manin.unitary_marked_partial_reinsert
#check Manin.unitary_unused_density_nonneg
#print axioms Manin.unitary_unused_density_nonneg
#check Manin.unitary_unused_expansion
#print axioms Manin.unitary_unused_expansion
#check Manin.unitary_unused_box_bound
#print axioms Manin.unitary_unused_box_bound
#check Manin.unitary_unused_measure_nonneg
#print axioms Manin.unitary_unused_measure_nonneg
#check Manin.unitary_unused_mass
#print axioms Manin.unitary_unused_mass
#check Manin.unitary_unused_domination
#print axioms Manin.unitary_unused_domination
#check Manin.unitary_unused_local_one
#print axioms Manin.unitary_unused_local_one
#check Manin.unitary_unused_local_mass
#print axioms Manin.unitary_unused_local_mass
#check Manin.unitary_unused_local_average_eq
#print axioms Manin.unitary_unused_local_average_eq
#check Manin.unitary_unused_local_domination
#print axioms Manin.unitary_unused_local_domination
#check Manin.unitary_mark_slice_disjoint
#print axioms Manin.unitary_mark_slice_disjoint
#check Manin.unitary_marked_slice_pair
#print axioms Manin.unitary_marked_slice_pair
#check Manin.unitary_marked_slice_measure
#print axioms Manin.unitary_marked_slice_measure
#check Manin.unitary_deleted_normalize
#print axioms Manin.unitary_deleted_normalize
#check Manin.unitary_marked_delete
#print axioms Manin.unitary_marked_delete
#check Manin.unitary_mark_round_cost
#print axioms Manin.unitary_mark_round_cost
#check Manin.unitary_mark_round_limits
#print axioms Manin.unitary_mark_round_limits
#check Manin.unitary_marked_delete_pair
#print axioms Manin.unitary_marked_delete_pair
#check Manin.unitary_deletion_domination
#print axioms Manin.unitary_deletion_domination
#check Manin.unitary_deletion_average_eq
#print axioms Manin.unitary_deletion_average_eq
#check Manin.unitary_deletion_outer_mass
#print axioms Manin.unitary_deletion_outer_mass
#check Manin.unitary_deletion_residual_norm
#print axioms Manin.unitary_deletion_residual_norm
#check Manin.unitary_intervening_card
#print axioms Manin.unitary_intervening_card
#check Manin.unitary_active_card
#print axioms Manin.unitary_active_card
#check Manin.unitary_deletion_count
#print axioms Manin.unitary_deletion_count
#check Manin.unitary_initial_deletion_count
#print axioms Manin.unitary_initial_deletion_count
#check Manin.unitary_mark_transition_uniform
#print axioms Manin.unitary_mark_transition_uniform
#check Manin.unitary_mark_tail_empty
#print axioms Manin.unitary_mark_tail_empty
#check Manin.unitary_mark_tail
#print axioms Manin.unitary_mark_tail
#check Manin.unitary_mark_depth_scales
#print axioms Manin.unitary_mark_depth_scales
#check Manin.unitary_mark_deletion_limits
#print axioms Manin.unitary_mark_deletion_limits
#check Manin.unitary_mark_final_weights
#print axioms Manin.unitary_mark_final_weights
#check Manin.unitary_mark_final_grid
#print axioms Manin.unitary_mark_final_grid
#check Manin.unitary_mark_final_scales
#print axioms Manin.unitary_mark_final_scales
#check Manin.unitary_mark_final_cells
#print axioms Manin.unitary_mark_final_cells
#check Manin.unitary_mark_final_mesh
#print axioms Manin.unitary_mark_final_mesh
#check Manin.unitary_mark_final_fibre
#print axioms Manin.unitary_mark_final_fibre
#check Manin.unitary_mark_final_partition
#print axioms Manin.unitary_mark_final_partition
#check Manin.unitary_mark_final_compare
#print axioms Manin.unitary_mark_final_compare
#check Manin.unitary_actual_support
#print axioms Manin.unitary_actual_support
#check Manin.unitary_actual_primeToIdeal
#print axioms Manin.unitary_actual_primeToIdeal
#check Manin.unitary_actual_residue
#print axioms Manin.unitary_actual_residue
#check Manin.unitary_actual_residue_family
#print axioms Manin.unitary_actual_residue_family
#check Manin.unitary_actual_residue_coset
#print axioms Manin.unitary_actual_residue_coset
#check Manin.unitary_actual_prime_count
#print axioms Manin.unitary_actual_prime_count
#check Manin.unitary_actual_prime_data
#print axioms Manin.unitary_actual_prime_data
#check Manin.unitary_actual_first_contact
#print axioms Manin.unitary_actual_first_contact
#check Manin.unitary_mark_divisions
#print axioms Manin.unitary_mark_divisions
#check Manin.unitary_mark_deletion_law
#print axioms Manin.unitary_mark_deletion_law
#check Manin.unitary_mark_final_handoff
#print axioms Manin.unitary_mark_final_handoff
#check Manin.unitary_mark_handoff
#print axioms Manin.unitary_mark_handoff
#check Manin.unitary_actual_narrow_label
#print axioms Manin.unitary_actual_narrow_label
#check Manin.unitary_actual_narrow
#print axioms Manin.unitary_actual_narrow
#check Manin.unitary_actual_exponent_support
#print axioms Manin.unitary_actual_exponent_support
#check Manin.unitary_actual_euler_factors
#print axioms Manin.unitary_actual_euler_factors
#check Manin.unitary_actual_euler_strict
#print axioms Manin.unitary_actual_euler_strict
#check Manin.unitary_actual_euler
#print axioms Manin.unitary_actual_euler
#check Manin.unitary_actual_euler_convolution
#print axioms Manin.unitary_actual_euler_convolution
#check Manin.unitary_actual_idele
#print axioms Manin.unitary_actual_idele
#check Manin.unitary_actual_idele_support
#print axioms Manin.unitary_actual_idele_support
#check Manin.unitary_actual_idele_phase
#print axioms Manin.unitary_actual_idele_phase
#check Manin.unitary_actual_idele_windows
#print axioms Manin.unitary_actual_idele_windows
#check Manin.unitary_actual_idele_family
#print axioms Manin.unitary_actual_idele_family
#check Manin.unitary_torus_log_eval
#print axioms Manin.unitary_torus_log_eval
#check Manin.unitary_torus_norm_one
#print axioms Manin.unitary_torus_norm_one
#check Manin.unitary_torus_principal
#print axioms Manin.unitary_torus_principal
#check Manin.unitary_torus_class_log_mk
#print axioms Manin.unitary_torus_class_log_mk
#check Manin.unitary_torus_class_eval
#print axioms Manin.unitary_torus_class_eval
#check Manin.unitary_torus_kernel_compact
#print axioms Manin.unitary_torus_kernel_compact
#check Manin.unitary_torus_arch_pair
#print axioms Manin.unitary_torus_arch_pair
#check Manin.unitary_torus_log_surjective
#print axioms Manin.unitary_torus_log_surjective
#check Manin.unitary_torus_order_scale
#print axioms Manin.unitary_torus_order_scale
#check Manin.unitary_torus_form_mass
#print axioms Manin.unitary_torus_form_mass
#check Manin.unitary_torus_reference_mass
#print axioms Manin.unitary_torus_reference_mass
#check Manin.unitary_torus_trace_error
#print axioms Manin.unitary_torus_trace_error
#check Manin.unitary_torus_rational_groups
#print axioms Manin.unitary_torus_rational_groups
#check Manin.unitary_torus_rational_error
#print axioms Manin.unitary_torus_rational_error
#check Manin.unitary_torus_restrict_invariant
#print axioms Manin.unitary_torus_restrict_invariant
#check Manin.unitary_torus_valuation_fixed
#print axioms Manin.unitary_torus_valuation_fixed
#check Manin.unitary_torus_valuation_orbit
#print axioms Manin.unitary_torus_valuation_orbit
#check Manin.unitary_torus_boundary_eval
#print axioms Manin.unitary_torus_boundary_eval
#check Manin.unitary_torus_boundary_transpose
#print axioms Manin.unitary_torus_boundary_transpose
#check Manin.unitary_torus_real_boundary_eval
#print axioms Manin.unitary_torus_real_boundary_eval
#check Manin.unitary_torus_integral_section
#print axioms Manin.unitary_torus_integral_section
#check Manin.unitary_torus_boundary_surjective
#print axioms Manin.unitary_torus_boundary_surjective
#check Manin.unitary_torus_boundary_kernel
#print axioms Manin.unitary_torus_boundary_kernel
#check Manin.unitary_torus_covolume
#print axioms Manin.unitary_torus_covolume
#check Manin.unitary_torus_multiplicative_haar
#print axioms Manin.unitary_torus_multiplicative_haar
#check Manin.unitary_torus_discriminant
#print axioms Manin.unitary_torus_discriminant
#check Manin.unitary_torus_counting_scale
#print axioms Manin.unitary_torus_counting_scale
#check Manin.unitary_torus_norm_log
#print axioms Manin.unitary_torus_norm_log
#check Manin.unitary_torus_norm_logs
#print axioms Manin.unitary_torus_norm_logs
#check Manin.unitary_torus_zero_rank
#print axioms Manin.unitary_torus_zero_rank
#check Manin.unitary_torus_disintegration
#print axioms Manin.unitary_torus_disintegration
#check Manin.unitary_torus_measure_index
#print axioms Manin.unitary_torus_measure_index
#check Manin.unitary_torus_ono_mass
#print axioms Manin.unitary_torus_ono_mass
#check Manin.unitary_torus_measure_section
#print axioms Manin.unitary_torus_measure_section
#check Manin.unitary_torus_measure
#print axioms Manin.unitary_torus_measure
#check Manin.unitary_boundary_character_diagonal
#print axioms Manin.unitary_boundary_character_diagonal
#check Manin.unitary_boundary_class_power
#print axioms Manin.unitary_boundary_class_power
#check Manin.unitary_torus_pullback_zero
#print axioms Manin.unitary_torus_pullback_zero
#check Manin.unitary_boundary_pullback_zero
#print axioms Manin.unitary_boundary_pullback_zero
#check Manin.unitary_boundary_pullback_exponent
#print axioms Manin.unitary_boundary_pullback_exponent
#check Manin.unitary_torus_extend_restrict
#print axioms Manin.unitary_torus_extend_restrict
#check Manin.unitary_torus_finite_section
#print axioms Manin.unitary_torus_finite_section
#check Manin.unitary_torus_extend_unique
#print axioms Manin.unitary_torus_extend_unique
#check Manin.unitary_boundary_lift_iff
#print axioms Manin.unitary_boundary_lift_iff
#check Manin.unitary_boundary_lift
#print axioms Manin.unitary_boundary_lift
#check Manin.unitary_torus_boundary_order
#print axioms Manin.unitary_torus_boundary_order
#check Manin.unitary_torus_selected_order
#print axioms Manin.unitary_torus_selected_order
#check Manin.unitary_torus_restriction_extend
#print axioms Manin.unitary_torus_restriction_extend
#check Manin.unitary_torus_restriction_zero
#print axioms Manin.unitary_torus_restriction_zero
#check Manin.unitary_torus_selected_iff
#print axioms Manin.unitary_torus_selected_iff
#check Manin.unitary_torus_selected_surjective
#print axioms Manin.unitary_torus_selected_surjective
#check Manin.unitary_torus_selected_kernel
#print axioms Manin.unitary_torus_selected_kernel
#check Manin.unitary_torus_finite_orders
#print axioms Manin.unitary_torus_finite_orders
#check Manin.unitary_torus_selected_orthogonality
#print axioms Manin.unitary_torus_selected_orthogonality
#check Manin.unitary_boundary_log_module
#print axioms Manin.unitary_boundary_log_module
#check Manin.unitary_torus_boundary_place
#print axioms Manin.unitary_torus_boundary_place
#check Manin.unitary_torus_boundary_global
#print axioms Manin.unitary_torus_boundary_global
#check Manin.unitary_boundary_arch_log
#print axioms Manin.unitary_boundary_arch_log
#check Manin.unitary_boundary_arch_section
#print axioms Manin.unitary_boundary_arch_section
#check Manin.unitary_boundary_arch_trivial
#print axioms Manin.unitary_boundary_arch_trivial
#check Manin.unitary_torus_idele_descent
#print axioms Manin.unitary_torus_idele_descent
#check Manin.unitary_torus_idele_selected_iff
#print axioms Manin.unitary_torus_idele_selected_iff
#check Manin.unitary_torus_idele_family
#print axioms Manin.unitary_torus_idele_family
#check Manin.unitary_torus_idele_support
#print axioms Manin.unitary_torus_idele_support
#check Manin.unitary_torus_selected_idele_family
#print axioms Manin.unitary_torus_selected_idele_family
#check Manin.unitary_torus_idele_contact
#print axioms Manin.unitary_torus_idele_contact
#check Manin.unitary_torus_idele_geometric
#print axioms Manin.unitary_torus_idele_geometric
#check Manin.unitary_torus_idele_prime_data
#print axioms Manin.unitary_torus_idele_prime_data
#check Manin.unitary_torus_window_row
#print axioms Manin.unitary_torus_window_row
#check Manin.unitary_torus_first_contact
#print axioms Manin.unitary_torus_first_contact
#check Manin.unitary_torus_idele_windows
#print axioms Manin.unitary_torus_idele_windows
#check Manin.unitary_torus_idele_window
#print axioms Manin.unitary_torus_idele_window
#check Manin.unitary_torus_selected_windows
#print axioms Manin.unitary_torus_selected_windows
#check Manin.unitary_torus_local_estimate
#print axioms Manin.unitary_torus_local_estimate
#check Manin.unitary_torus_trivial_rows
#print axioms Manin.unitary_torus_trivial_rows
#check Manin.unitary_torus_rows
#print axioms Manin.unitary_torus_rows
#check Manin.unitary_torus_rows_window
#print axioms Manin.unitary_torus_rows_window
#check Manin.unitary_torus_peyre_factors
#print axioms Manin.unitary_torus_peyre_factors
#check Manin.unitary_torus_product
#print axioms Manin.unitary_torus_product
#check Manin.unitary_torus_box
#print axioms Manin.unitary_torus_box
#check Manin.entropy_gain_nonneg
#check Manin.entropy_step_pos
#check Manin.entropy_grid_block
#check Manin.entropy_step_loss
#check Manin.entropy_grid_gain
#check Manin.entropy_fiber_pos
#check Manin.entropy_relative_mem
#check Manin.entropy_sample
#check Manin.entropy_excess_bounds
#check Manin.entropy_refinement_gain
#check Manin.entropy_refinement_mono
#check Manin.entropy_refinement_summable
#check Manin.entropy_refinement
#print axioms Manin.entropy_refinement
#check Manin.entropy_excess_telescope
#check Manin.entropy_excess_increment
#print axioms Manin.entropy_excess_telescope
#print axioms Manin.entropy_excess_increment
#check Manin.unitary_torus_fourier_orthogonality
#print axioms Manin.unitary_torus_fourier_orthogonality
#check Manin.unitary_torus_fourier_coeff
#print axioms Manin.unitary_torus_fourier_coeff
#check Manin.unitary_torus_fourier_haar
#print axioms Manin.unitary_torus_fourier_haar
#check Manin.unitary_torus_fourier_scale
#print axioms Manin.unitary_torus_fourier_scale
#check Manin.unitary_torus_fourier_measure
#print axioms Manin.unitary_torus_fourier_measure
#check Manin.unitary_torus_fourier_brauer
#print axioms Manin.unitary_torus_fourier_brauer
#check Manin.unitary_torus_quotient_test
#print axioms Manin.unitary_torus_quotient_test
#check Manin.unitary_torus_quotient_measure
#print axioms Manin.unitary_torus_quotient_measure
#check Manin.unitary_torus_counting_injective
#print axioms Manin.unitary_torus_counting_injective
#check Manin.unitary_torus_periodize
#print axioms Manin.unitary_torus_periodize
#check Manin.unitary_torus_selected_neighborhood
#print axioms Manin.unitary_torus_selected_neighborhood
#check Manin.unitary_torus_bump
#print axioms Manin.unitary_torus_bump
#check Manin.unitary_torus_unfold_ae
#print axioms Manin.unitary_torus_unfold_ae
#check Manin.unitary_torus_unfold
#print axioms Manin.unitary_torus_unfold
#check Manin.unitary_torus_jacobian
#print axioms Manin.unitary_torus_jacobian
#check Manin.unitary_torus_partial
#print axioms Manin.unitary_torus_partial
#check Manin.unitary_actual_inactive_tuple
#print axioms Manin.unitary_actual_inactive_tuple
#check Manin.unitary_actual_inactive_rows
#print axioms Manin.unitary_actual_inactive_rows
#check Manin.unitary_actual_inactive_indexing
#print axioms Manin.unitary_actual_inactive_indexing
#check Manin.unitary_actual_inactive_strict
#print axioms Manin.unitary_actual_inactive_strict
#check Manin.unitary_actual_inactive_euler
#print axioms Manin.unitary_actual_inactive_euler
#check Manin.unitary_actual_inactive_convolution
#print axioms Manin.unitary_actual_inactive_convolution
#check Manin.unitary_actual_inactive_phase
#print axioms Manin.unitary_actual_inactive_phase
#check Manin.unitary_mark_initial_threshold
#print axioms Manin.unitary_mark_initial_threshold
#check Manin.unitary_mark_initial_comparison
#print axioms Manin.unitary_mark_initial_comparison
#check Manin.unitary_mark_grid_limits_bracketed
#print axioms Manin.unitary_mark_grid_limits_bracketed
#check Manin.unitary_mark_round_limits_bracketed
#print axioms Manin.unitary_mark_round_limits_bracketed
#check Manin.unitary_mark_deletion_limits_bracketed
#print axioms Manin.unitary_mark_deletion_limits_bracketed
#check Manin.unitary_mark_handoff_bracketed
#print axioms Manin.unitary_mark_handoff_bracketed
#check Manin.entropy_auxiliary_swap_earlier
#print axioms Manin.entropy_auxiliary_swap_earlier
#check Manin.entropy_auxiliary_swap_stage
#print axioms Manin.entropy_auxiliary_swap_stage
#check Manin.entropy_auxiliary_swap_original
#print axioms Manin.entropy_auxiliary_swap_original
#check Manin.entropy_auxiliary_swap_copy
#print axioms Manin.entropy_auxiliary_swap_copy
#check Manin.entropy_auxiliary_swap_weight
#print axioms Manin.entropy_auxiliary_swap_weight
#check Manin.entropy_auxiliary_swap_prefix
#print axioms Manin.entropy_auxiliary_swap_prefix
#check Manin.hom_brauer_sum_split
#print axioms Manin.hom_brauer_sum_split
#check Manin.hom_brauer_card
#print axioms Manin.hom_brauer_card
#check Manin.hom_brauer_norm_sub_le
#print axioms Manin.hom_brauer_norm_sub_le
#check Manin.hom_brauer_isLittleO
#print axioms Manin.hom_brauer_isLittleO
#check Manin.hom_brauer_limit_iff
#print axioms Manin.hom_brauer_limit_iff
#check Manin.hom_brauer_norm
#print axioms Manin.hom_brauer_norm
#check Manin.hom_brauer_eval_sum
#print axioms Manin.hom_brauer_eval_sum
#check Manin.hom_brauer_average
#print axioms Manin.hom_brauer_average
#check Manin.hom_brauer_set_subset
#print axioms Manin.hom_brauer_set_subset
#check Manin.hom_brauer_eval_split
#print axioms Manin.hom_brauer_eval_split
#check Manin.hom_brauer_measurableSet
#print axioms Manin.hom_brauer_measurableSet
#check Manin.hom_brauer_orbit_sum
#print axioms Manin.hom_brauer_orbit_sum
#check Manin.hom_brauer_integrable
#print axioms Manin.hom_brauer_integrable
#check Manin.hom_brauer_bounded
#print axioms Manin.hom_brauer_bounded
#check Manin.hom_brauer_push
#print axioms Manin.hom_brauer_push
#check Manin.hom_brauer_extending_sum
#print axioms Manin.hom_brauer_extending_sum
#check Manin.hom_brauer_window_split
#print axioms Manin.hom_brauer_window_split
#check Manin.hom_brauer_window_error
#print axioms Manin.hom_brauer_window_error
#check Manin.hom_brauer_window_reduction
#print axioms Manin.hom_brauer_window_reduction
#check Manin.hom_brauer_window_limit
#print axioms Manin.hom_brauer_window_limit
#check Manin.hom_brauer_comparisonMean
#print axioms Manin.hom_brauer_comparisonMean
#check Manin.hom_brauer_adelic_split
#print axioms Manin.hom_brauer_adelic_split
#check Manin.hom_brauer_adelic_reduction
#print axioms Manin.hom_brauer_adelic_reduction
#check Manin.hom_brauer_orbit_terms
#print axioms Manin.hom_brauer_orbit_terms
#check Manin.hom_brauer_bumpError
#print axioms Manin.hom_brauer_bumpError
#check Manin.hom_brauer_example_bridge
#print axioms Manin.hom_brauer_example_bridge
#check Manin.hom_brauer_example_strict
#print axioms Manin.hom_brauer_example_strict
#check Manin.hom_brauer_example_escape
#print axioms Manin.hom_brauer_example_escape
#check Manin.hom_brauer_example_discontinuous
#print axioms Manin.hom_brauer_example_discontinuous
#check Manin.hom_brauer_example_box
#print axioms Manin.hom_brauer_example_box
#check Manin.hom_brauer_example_integral
#print axioms Manin.hom_brauer_example_integral
#check Manin.hom_brauer_example_line
#print axioms Manin.hom_brauer_example_line
#check Manin.hom_brauer_example_window
#print axioms Manin.hom_brauer_example_window
#check Manin.hom_brauer_example_untwisted
#print axioms Manin.hom_brauer_example_untwisted
#check Manin.hom_brauer_example_ramified
#print axioms Manin.hom_brauer_example_ramified
#check Manin.hom_brauer_example_limit
#print axioms Manin.hom_brauer_example_limit
