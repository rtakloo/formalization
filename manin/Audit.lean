import Manin
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
import Lean.ProjFns

/- Enumerate imported project declarations, including generated safe ones. Code
generation can add unsafe implementation helpers with `lcProof`; exclude only
those unsafe helpers, and reject source-authored unsafe declarations. Use the
kernel environment for transitive axioms of every safe declaration.
`AuditReport.lean` holds the optional type and axiom transcript. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms : Array String := #[]
  let mut defs : Array String := #[]
  let mut skippedUnsafe := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Manin).isPrefixOf m then
      for n in md.constNames do
        match env.checked.get.find? n with
        | some ci =>
          if ci.isUnsafe then
            if (← findDeclarationRangesCore? n).isSome then
              throwError "Source-authored unsafe declaration {n}"
            skippedUnsafe := skippedUnsafe + 1
          else
            roots := roots.push n
        | none => throwError "Project declaration missing from checked environment {n}"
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
  logInfo m!"Audited {unique.toList.length} distinct safe declarations in {roots.size} module entries; excluded {skippedUnsafe} generated unsafe code helpers. Axioms {s.axioms}"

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
    `Manin.entropy_positive_support_sum,
    `Manin.entropy_relative_positive_support,
    `Manin.entropy_excess_positive_support,
    `Manin.entropy_event_positive_support,
    `Manin.entropy_positive_support_mass_one,
    `Manin.entropy_positive_support_equiv_weight,
    `Manin.entropy_refinement_positive_support,
    `Manin.entropy_refinement_nonneg,
    `Manin.entropy_recorded_trace_eq_actual,
    `Manin.entropy_trace_determined_by_base_reductions,
    `Manin.entropy_auxiliary_copy_record_trace,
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
    `Manin.hom_brauer_example_limit,
    `Manin.hom_period_uniform,
    `Manin.hom_period_good,
    `Manin.hom_orbit_majorant,
    `Manin.hom_character_box,
    `Manin.hom_period_mean,
    `Manin.hom_box_integrable,
    `Manin.hom_orbit_summable,
    `Manin.hom_orbit_box_bound,
    `Manin.hom_period_replace,
    `Manin.hom_period_function,
    `Manin.hom_class_pairing,
    `Manin.hom_orbit_multiplicity,
    `Manin.hom_test_box,
    `Manin.hom_test_measurable,
    `Manin.hom_period_sum_one,
    `Manin.hom_period_sum_bounded,
    `Manin.hom_period_sum_replace,
    `Manin.hom_period_bumpError,
    `Manin.hom_period_comparison,
    `Manin.hom_period_example_inputs,
    `Manin.hom_period_example_limit,
    `Manin.hom_period_example_mean,
    `Manin.hom_class_eq,
    `Manin.hom_class_iff,
    `Manin.hom_class_self,
    `Manin.hom_class_surjective,
    `Manin.hom_localize_class,
    `Manin.hom_class_global,
    `Manin.hom_near_equiv,
    `Manin.hom_adelic_iff,
    `Manin.hom_adelic_congr,
    `Manin.hom_orbit_near,
    `Manin.hom_adelic_trivial,
    `Manin.hom_eval_character,
    `Manin.hom_orbit_support,
    `Manin.hom_orbit_multiplicity_eq,
    `Manin.hom_orbit_weight_pos,
    `Manin.hom_orbit_fourier,
    `Manin.hom_orbit_fourier_integral,
    `Manin.hom_example_galois,
    `Manin.hom_example_places,
    `Manin.hom_example_stabilizer,
    `Manin.hom_example_value_injective,
    `Manin.hom_example_value_cases,
    `Manin.hom_example_sign_add,
    `Manin.hom_example_hasse,
    `Manin.hom_example_integral,
    `Manin.hom_example_pairing,
    `Manin.hom_example_mass,
    `Manin.hom_example_sum,
    `Manin.hom_example_fourier,
    `Manin.unitary_actual_cusp_support,
    `Manin.unitary_actual_cusp_mem,
    `Manin.unitary_actual_cusp_count,
    `Manin.unitary_actual_cusp_prime,
    `Manin.unitary_actual_cusp_log,
    `Manin.unitary_actual_cusp_strip,
    `Manin.unitary_actual_cusp_division,
    `Manin.unitary_actual_cusp_loss,
    `Manin.unitary_actual_cusp_prescription,
    `Manin.unitary_actual_cusp_enlarged,
    `Manin.unitary_actual_cusp_deletion,
    `Manin.unitary_actual_volume_conductor,
    `Manin.unitary_actual_volume_residue,
    `Manin.unitary_actual_volume_rows,
    `Manin.unitary_actual_volume_zero,
    `Manin.unitary_actual_volume_untwisted,
    `Manin.unitary_actual_volume_bound,
    `Manin.unitary_actual_volume,
    `Manin.unitary_actual_volume_at_conductor,
    `Manin.unitary_actual_cusp_partial,
    `Manin.unitary_actual_cusp_insertion,
    `Manin.unitary_actual_cusp_small_euler,
    `Manin.unitary_actual_cusp_small_insertion,
    `Manin.unitary_actual_cusp_large_insertion,
    `Manin.unitary_actual_cusp_combine,
    `Manin.unitary_actual_cusp_fiber_average,
    `Manin.unitary_actual_volume_peyre,
    `Manin.unitary_actual_place_errors,
    `Manin.unitary_actual_mix_cell,
    `Manin.unitary_actual_mix_mesh,
    `Manin.unitary_actual_mix_mesh_decay,
    `Manin.unitary_actual_mix_dyadic,
    `Manin.unitary_actual_mix_parent_mem,
    `Manin.unitary_actual_mix_disjoint,
    `Manin.unitary_actual_mix_cover,
    `Manin.unitary_actual_mix_mass,
    `Manin.entropy_auxiliary_weight_sum,
    `Manin.entropy_auxiliary_stage_mass,
    `Manin.hom_complex_limit,
    `Manin.hom_complex_deviation_norm,
    `Manin.hom_complex_deviation_ofReal,
    `Manin.hom_complex_deviation_ge,
    `Manin.hom_complex_deviation_le,
    `Manin.hom_complex_deviation_iff,
    `Manin.hom_complex_mean,
    `Manin.hom_complex_mean_parts,
    `Manin.hom_complex_split,
    `Manin.hom_complex_replace,
    `Manin.hom_complex_sum_ofReal,
    `Manin.hom_complex_sum_bounded,
    `Manin.hom_complex_sum_replace,
    `Manin.hom_model_period,
    `Manin.hom_model_period_real,
    `Manin.hom_model_bound,
    `Manin.hom_model_integrable,
    `Manin.hom_model_parts,
    `Manin.hom_model_measurable,
    `Manin.hom_model_limits,
    `Manin.hom_model_mean,
    `Manin.hom_model_sum_replace,
    `Manin.hom_model_example_period,
    `Manin.hom_model_example_limit,
    `Manin.hom_model_example_mean,
    `Manin.unitary_actual_mix_frames,
    `Manin.unitary_contact_variation,
    `Manin.entropy_auxiliary_stage_slice,
    `Manin.entropy_auxiliary_original_slice,
    `Manin.unitary_contact_expansion,
    `Manin.unitary_contact_term_bound,
    `Manin.unitary_contact_product_bound,
    `Manin.unitary_contact_power_summable,
    `Manin.unitary_contact_prime_tail,
    `Manin.unitary_contact_replacement,
    `Manin.hom_height_sum_ofReal,
    `Manin.hom_height_orbit_ofReal,
    `Manin.hom_height_sum_one,
    `Manin.hom_height_sum_split,
    `Manin.hom_height_sum_abs,
    `Manin.hom_height_orbit_split,
    `Manin.hom_height_sum_replace,
    `Manin.hom_model_height_replace,
    `Manin.entropy_auxiliary_later_independent,
    `Manin.entropy_auxiliary_later_forget,
    `Manin.reference_finite_product_lower,
    `Manin.unitary_contact_box_of_partition,
    `Manin.unitary_contact_integral_lower,
    `Manin.unitary_contact_complement_bound,
    `Manin.unitary_contact_box_of_splitting,
    `Manin.unitary_contact_tail_tendsto,
    `Manin.unitary_contact_replacement_of_exhaustion,
    `Manin.unitary_contact_replacement_uniform,
    `Manin.complex_transported_ofReal,
    `Manin.bumpError_of_complex,
    `Manin.complex_transported_split,
    `Manin.complex_smoothed_split,
    `Manin.complexBumpError_of_real,
    `Manin.hom_height_term_ofReal,
    `Manin.hom_height_mean_ofReal,
    `Manin.hom_height_marginal_split,
    `Manin.hom_height_real_integrable,
    `Manin.hom_height_integrable,
    `Manin.hom_height_mean_split,
    `Manin.hom_height_mean_bounded,
    `Manin.hom_height_term_split,
    `Manin.hom_height_brauer_split,
    `Manin.hom_height_brauer_reduction,
    `Manin.hom_height_orbit_terms,
    `Manin.hom_height_orbit_mean,
    `Manin.hom_height_sum_mean,
    `Manin.hom_height_bumpError,
    `Manin.hom_height_comparison,
    `Manin.hom_height_smoothed_bounded,
    `Manin.hom_model_height_mean,
    `Manin.entropy_attained_projection_eq,
    `Manin.entropy_attained_fiber_factorization,
    `Manin.entropy_attained_fiber_excess_mono,
    `Manin.entropy_attained_positive_support_excess_mono,
    `Manin.unitary_actual_mix_frames_uniform,
    `Manin.unitary_actual_mix_cutoff,
    `Manin.unitary_actual_mix_limit,
    `Manin.entropy_target_bounds,
    `Manin.entropy_pack_flatten,
    `Manin.entropy_flatten_pack,
    `Manin.entropy_leaf_once,
    `Manin.entropy_leaf_count,
    `Manin.entropy_flatten_factors,
    `Manin.entropy_flatten_weight,
    `Manin.unitary_mix_parent_sum,
    `Manin.unitary_mix_reindex_of_window,
    `Manin.complex_height_test_re,
    `Manin.complex_height_test_im,
    `Manin.complex_height_test_ofReal,
    `Manin.complex_target_ofReal,
    `Manin.complex_target_split,
    `Manin.meanLimit_of_complex,
    `Manin.complexMeanLimit_of_real,
    `Manin.finite_compacts_of_adelicData,
    `Manin.hom_height_mean_limit,
    `Manin.hom_height_mean_boundary,
    `Manin.hom_height_mean_brauer,
    `Manin.complex_smoothed_limit,
    `Manin.complex_transported_one,
    `Manin.complex_translated_limit,
    `Manin.hom_height_translated_limit,
    `Manin.hom_height_translated,
    `Manin.unitary_mark_final_collision_fibre,
    `Manin.unitary_final_collision_decay,
    `Manin.unitary_mark_final_collision,
    `Manin.unitary_mix_fiber_sum,
    `Manin.unitary_mix_fiber_coeff_support,
    `Manin.unitary_mix_points_to_parents,
    `Manin.unitary_mark_final_support_collision,
    `Manin.unitary_final_support_collision_norm,
    `Manin.entropy_tail_read,
    `Manin.entropy_tail_product,
    `Manin.entropy_tail_sum,
    `Manin.entropy_law_integers,
    `Manin.entropy_law_product,
    `Manin.entropy_law_sum,
    `Manin.entropySampleBridge,
    `Manin.entropy_sample_coordinates,
    `Manin.entropy_sample_inverse,
    `Manin.entropy_sample_mass,
    `Manin.entropy_sample_nonneg,
    `Manin.entropy_sample_sum,
    `Manin.entropy_nested_sample_sum,
    `Manin.entropy_sample_normalized,
    `Manin.entropy_sample_collision,
    `Manin.Replay.run_eq,
    `Manin.Replay.decode,
    `Manin.Replay.replay,
    `Manin.Replay.attained,
    `Manin.Replay.finite_replay,
    `Manin.Replay.finite_images,
    `Manin.Replay.Test.collision,
    `Manin.entropy_gain_conditional,
    `Manin.entropy_gain_slice,
    `Manin.entropy_gain_average,
    `Manin.entropy_gain_increment,
    `Manin.entropy_gain_grid,
    `Manin.entropy_gain_stage,
    `Manin.entropy_gain_union,
    `Manin.Replay.Cut.mass,
    `Manin.Replay.Cut.push,
    `Manin.Replay.Cut.weight,
    `Manin.Replay.move_mass,
    `Manin.Replay.next_nonneg,
    `Manin.Replay.next_probability,
    `Manin.Replay.replay_union,
    `Manin.Replay.splitStage_mass,
    `Manin.Replay.stage_law,
    `Manin.Replay.stage_replay,
    `Manin.Replay.Arithmetic.arithmetic_replay,
    `Manin.Replay.Arithmetic.arithmetic_union,
    `Manin.Replay.Arithmetic.best_unique,
    `Manin.Replay.Arithmetic.collision,
    `Manin.Replay.Arithmetic.insert_best,
    `Manin.Replay.Arithmetic.later_integral,
    `Manin.Replay.Arithmetic.live_mul,
    `Manin.Replay.Arithmetic.passive,
    `Manin.Replay.Arithmetic.step_correct,
    `Manin.Replay.Arithmetic.target_eq,
    `Manin.Replay.Canonical.indices,
    `Manin.Replay.Canonical.family_indices,
    `Manin.Replay.Canonical.ordinal,
    `Manin.Replay.Canonical.obstruction,
    `Manin.Replay.Canonical.observed,
    `Manin.Replay.Canonical.family_obs,
    `Manin.Replay.Canonical.family_weight,
    `Manin.Replay.Canonical.family_law,
    `Manin.Replay.Canonical.pool_nn,
    `Manin.Replay.Canonical.pool_one,
    `Manin.Replay.Canonical.run_eq_iff_finish,
    `Manin.Replay.Canonical.relative_transport,
    `Manin.Replay.Canonical.transfer_bad,
    `Manin.Replay.Canonical.close_eq,
    `Manin.Replay.Canonical.coarse_fibers,
    `Manin.Replay.Canonical.fine_fibers,
    `Manin.Replay.Canonical.event_iff,
    `Manin.Replay.Canonical.record_union,
    `Manin.Replay.Canonical.frames_correct,
    `Manin.Replay.Canonical.frame_union,
    `Manin.Replay.Canonical.future_frames,
    `Manin.Replay.Canonical.full_frame_union,
    `Manin.Replay.Canonical.marginal58,
    `Manin.Replay.Canonical.sums58,
    `Manin.Replay.Canonical.relative58,
    `Manin.Replay.Canonical.pages_length,
    `Manin.Replay.Canonical.pages_inj,
    `Manin.Replay.Canonical.front_eq,
    `Manin.Replay.Canonical.advance_eq,
    `Manin.Replay.Canonical.balance,
    `Manin.Replay.Canonical.chronological,
    `Manin.Replay.Canonical.decompose,
    `Manin.Replay.Canonical.split_at,
    `Manin.Replay.Canonical.coarse_global,
    `Manin.Replay.Canonical.fine_global,
    `Manin.Replay.Canonical.test_count,
    `Manin.Replay.Canonical.both_sums,
    `Manin.Replay.Canonical.global_event,
    `Manin.Replay.Canonical.global_bound,
    `Manin.Replay.Canonical.remaining_one,
    `Manin.Replay.Canonical.remaining_good,
    `Manin.Replay.Canonical.remaining_collision,
    `Manin.Replay.Canonical.remaining_step,
    `Manin.Replay.Canonical.fits_from_frames,
    `Manin.Replay.Canonical.full_depth,
    `Manin.Replay.Canonical.decor_eq_rational,
    `Manin.Replay.Canonical.selected_eq_rational,
    `Manin.Replay.Canonical.fitted_of_frames,
    `Manin.Replay.Canonical.remaining_seek,
    `Manin.Replay.Canonical.remaining_actual,
    `Manin.Replay.Canonical.record_full_depth,
    `Manin.prime_stage_windows_disjoint,
    `Manin.prime_stage_selected_disjoint,
    `Manin.prime_stage_ordinal,
    `Manin.prime_stage_weight_nonneg,
    `Manin.prime_stage_weight_one,
    `Manin.prime_stage_probability_transport,
    `Manin.prime_stage_weight_at,
    `Manin.prime_stage_laws,
    `Manin.prime_stage_pool_nonneg,
    `Manin.prime_stage_pool_one,
    `Manin.unitary_restrict_sample_sum,
    `Manin.unitary_active_contacts,
    `Manin.unitary_mark_deleted_contacts,
    `Manin.unitary_mark_contact_tail,
    `Manin.unitary_mark_contact_marginals,
    `Manin.unitary_mark_contact_complement,
    `Manin.unitary_mark_good_initial,
    `Manin.unitary_mark_good_final,
    `Manin.unitary_mark_restoration_cost,
    `Manin.unitary_mark_transition_witness,
    `Manin.unitary_factor_deletion_max,
    `Manin.unitary_factor_mass_nonneg,
    `Manin.unitary_factor_hit_bound,
    `Manin.unitary_factor_comparison,
    `Manin.unitary_factor_transition_bound,
    `Manin.unitary_factor_round_bound,
    `Manin.unitary_factor_round_final,
    `Manin.unitary_mark_boost_bound,
    `Manin.unitary_mark_final_omitted,
    `Manin.unitary_mark_final_partial,
    `Manin.unitary_mark_final_exception_union,
    `Manin.unitary_mark_final_partial_exact,
    `Manin.unitary_mark_final_partial_mesh,
    `Manin.unitary_mark_final_exception,
    `Manin.unitary_mark_final_lc,
    `Manin.unitary_mark_final_split,
    `Manin.unitary_mark_final_sample,
    `Manin.unitary_mark_final_places,
    `Manin.unitary_mark_final_restore,
    `Manin.unitary_mark_final_restore_bound,
    `Manin.unitary_mark_final_restricted_cell,
    `Manin.unitary_mark_final_smooth_upper,
    `Manin.unitary_mark_final_smooth,
    `Manin.unitary_mark_final_smooth_uniform,
    `Manin.unitary_block_collision,
    `Manin.unitary_excluded_card,
    `Manin.unitary_block_weight_cap,
    `Manin.unitary_block_collision_rate,
    `Manin.unitary_factor_comparison_of_restricted,
    `Manin.unitary_factor_comparison_round,
    `Manin.unitary_mark_terminal_strong,
    `Manin.unitary_section32_approximation,
    `Manin.unitary_mark_final_restricted_complement,
    `Manin.unitary_mark_final_smooth_realization,
    `Manin.unitary_frobenius_coverage,
    `Manin.unitary_frobenius_cyclic_restrictions,
    `Manin.unitary_frobenius_local_coboundary_iff,
    `Manin.unitary_continuous_frobenius_local_coboundary_iff,
    `Manin.unitary_excluded_support,
    `Manin.unitary_excluded_support_cover,
    `Manin.unitary_excluded_support_realization,
    `Manin.unitary_terminal_scale_data,
    `Manin.homQpgPrincipalNormal,
    `Manin.hom_qpg_delta_apply,
    `Manin.hom_qpg_span_val,
    `Manin.hom_qpg_C_unit,
    `Manin.hom_qpg_X_inj,
    `Manin.hom_qpg_X_unit,
    `Manin.hom_qpg_away_gcd,
    `Manin.hom_qpg_away_le,
    `Manin.hom_qpg_away_unit,
    `Manin.hom_qpg_base_change,
    `Manin.hom_qpg_basis,
    `Manin.hom_qpg_bidegree_twist,
    `Manin.hom_qpg_bidegrees,
    `Manin.hom_qpg_boundary_match,
    `Manin.hom_qpg_canonical_section,
    `Manin.hom_qpg_char_apply,
    `Manin.hom_qpg_character_match,
    `Manin.hom_qpg_chart_fraction,
    `Manin.hom_qpg_chart_gcd,
    `Manin.hom_qpg_chart_polynomial,
    `Manin.hom_qpg_chart_single,
    `Manin.hom_qpg_chart_trivial,
    `Manin.hom_qpg_clear,
    `Manin.hom_qpg_coboundaries_le,
    `Manin.hom_qpg_coboundaries_mem,
    `Manin.hom_qpg_cocycle_bidegree,
    `Manin.hom_qpg_cocycles_le,
    `Manin.hom_qpg_cone_single,
    `Manin.hom_qpg_const_mono,
    `Manin.hom_qpg_const_mono_inj,
    `Manin.hom_qpg_data_le,
    `Manin.hom_qpg_delta_local,
    `Manin.hom_qpg_descent,
    `Manin.hom_qpg_det_act,
    `Manin.hom_qpg_det_eq_zero,
    `Manin.hom_qpg_det_ne,
    `Manin.hom_qpg_diag_pow,
    `Manin.hom_qpg_diag_prime,
    `Manin.hom_qpg_diagonal_cocycle,
    `Manin.hom_qpg_diagonal_equiv,
    `Manin.hom_qpg_diagonal_transition,
    `Manin.hom_qpg_eval_apply,
    `Manin.hom_qpg_exact,
    `Manin.hom_qpg_extend_span,
    `Manin.hom_qpg_extends_exists,
    `Manin.hom_qpg_fiber_character,
    `Manin.hom_qpg_flip_act,
    `Manin.hom_qpg_frame_eq,
    `Manin.hom_qpg_frame_norm,
    `Manin.hom_qpg_frame_transition,
    `Manin.hom_qpg_galois_trivial,
    `Manin.hom_qpg_gcd_trivial,
    `Manin.hom_qpg_half_plane,
    `Manin.hom_qpg_ideal,
    `Manin.hom_qpg_incl_injective,
    `Manin.hom_qpg_incl_units_injective,
    `Manin.hom_qpg_invertible_bidegree,
    `Manin.hom_qpg_invertible_equiv,
    `Manin.hom_qpg_invertible_generators,
    `Manin.hom_qpg_invertible_restriction,
    `Manin.hom_qpg_ker_eq,
    `Manin.hom_qpg_laurent_units,
    `Manin.hom_qpg_le_away,
    `Manin.hom_qpg_line_cocycle,
    `Manin.hom_qpg_line_comm,
    `Manin.hom_qpg_line_equiv,
    `Manin.hom_qpg_line_match,
    `Manin.hom_qpg_line_transition,
    `Manin.hom_qpg_localF_mem,
    `Manin.hom_qpg_localF_val,
    `Manin.hom_qpg_local_cancel,
    `Manin.hom_qpg_local_eq,
    `Manin.hom_qpg_local_mem,
    `Manin.hom_qpg_local_ratio,
    `Manin.hom_qpg_local_zero,
    `Manin.hom_qpg_mono_val,
    `Manin.hom_qpg_open_equiv,
    `Manin.hom_qpg_open_trivial,
    `Manin.hom_qpg_open_units,
    `Manin.hom_qpg_opposite_character,
    `Manin.hom_qpg_overlap_eq,
    `Manin.hom_qpg_overlap_self,
    `Manin.hom_qpg_point_eq,
    `Manin.hom_qpg_points,
    `Manin.hom_qpg_res_class,
    `Manin.hom_qpg_res_surjective,
    `Manin.hom_qpg_res_twist,
    `Manin.hom_qpg_restrict_eq_zero,
    `Manin.hom_qpg_restrict_single,
    `Manin.hom_qpg_restriction_character,
    `Manin.hom_qpg_ring_mem,
    `Manin.hom_qpg_side_split,
    `Manin.hom_qpg_span_eq_one,
    `Manin.hom_qpg_span_span,
    `Manin.hom_qpg_twist_injective,
    `Manin.hom_qpg_twist_val,
    `Manin.hom_qpg_ufd_gcd,
    `Manin.hom_qpg_unimodular,
    `Manin.hom_qpg_units_away,
    `Manin.hom_qpg_units_chart,
    `Manin.hom_qpg_units_mem,
    `Manin.hom_qpg_units_mono,
    `Manin.hom_qpg_units_overlap,
    `Manin.hom_qpg_value_determines,
    `Manin.hom_qpg_value_generic,
    `Manin.hom_qpg_value_local,
    `Manin.hom_qpg_value_shift,
    `Manin.hom_qpg_value_single,
    `Manin.hom_qpg_value_twist,
    `Manin.hom_qpg_zpow_add,
    `Manin.hom_pci_act_measurable,
    `Manin.hom_pci_act_mul,
    `Manin.hom_pci_assemble_tendsto,
    `Manin.hom_pci_average,
    `Manin.hom_pci_bind,
    `Manin.hom_pci_chart_card,
    `Manin.hom_pci_chart_unique,
    `Manin.hom_pci_circle_coe,
    `Manin.hom_pci_circle_coe_pow,
    `Manin.hom_pci_circle_full_eq,
    `Manin.hom_pci_circle_kernel_mass,
    `Manin.hom_pci_circle_mean,
    `Manin.hom_pci_circle_nontrivial,
    `Manin.hom_pci_circle_normalized,
    `Manin.hom_pci_circle_one_component,
    `Manin.hom_pci_circle_polish,
    `Manin.hom_pci_circle_range,
    `Manin.hom_pci_circle_reps,
    `Manin.hom_pci_circle_root,
    `Manin.hom_pci_circle_tendsto,
    `Manin.hom_pci_common_homPeriod_tendsto,
    `Manin.hom_pci_compact_normalized,
    `Manin.hom_pci_compact_right,
    `Manin.hom_pci_component_coset,
    `Manin.hom_pci_component_range,
    `Manin.hom_pci_component_rational,
    `Manin.hom_pci_component_translate,
    `Manin.hom_pci_component_univ,
    `Manin.hom_pci_count,
    `Manin.hom_pci_count_invariant,
    `Manin.hom_pci_degree,
    `Manin.hom_pci_descend,
    `Manin.hom_pci_discrete_group,
    `Manin.hom_pci_exp_pow,
    `Manin.hom_pci_family_measurable,
    `Manin.hom_pci_family_q,
    `Manin.hom_pci_full_eq,
    `Manin.hom_pci_haar,
    `Manin.hom_pci_haar_finite,
    `Manin.hom_pci_homPeriod_tendsto,
    `Manin.hom_pci_homPeriod_tendsto_finite,
    `Manin.hom_pci_index,
    `Manin.hom_pci_integrable,
    `Manin.hom_pci_integrable_average,
    `Manin.hom_pci_integral,
    `Manin.hom_pci_integral_aux,
    `Manin.hom_pci_level,
    `Manin.hom_pci_level_weight_sum,
    `Manin.hom_pci_map_invariant,
    `Manin.hom_pci_map_measurable,
    `Manin.hom_pci_map_measurable_pair,
    `Manin.hom_pci_map_q,
    `Manin.hom_pci_mass,
    `Manin.hom_pci_null,
    `Manin.hom_pci_period_component,
    `Manin.hom_pci_period_measurable,
    `Manin.hom_pci_perm_count,
    `Manin.hom_pci_perm_degree,
    `Manin.hom_pci_perm_not_normal,
    `Manin.hom_pci_perm_reps,
    `Manin.hom_pci_q_left,
    `Manin.hom_pci_relindex_sup,
    `Manin.hom_pci_reps_card,
    `Manin.hom_pci_sigma_measurable,
    `Manin.hom_pci_sigma_mk,
    `Manin.hom_pci_sign_closed,
    `Manin.hom_pci_sign_mem,
    `Manin.hom_pci_sum,
    `Manin.hom_pci_sum_invariant,
    `Manin.hom_pci_tendsto,
    `Manin.hom_pci_tendsto_finite,
    `Manin.hom_pci_unique,
    `Manin.hom_pci_weight_sum,
    `Manin.Contact62.Contact.continuous_proj,
    `Manin.Contact62.Contact.finite_image,
    `Manin.Contact62.Contact.mass_nonneg,
    `Manin.Contact62.Contact.mass_one,
    `Manin.Contact62.Contact.measurable_preimage,
    `Manin.Contact62.Contact.proj_eq,
    `Manin.Contact62.Contact.pushed_apply,
    `Manin.Contact62.Contact.pushed_outside,
    `Manin.Contact62.common_nonneg,
    `Manin.Contact62.common_one,
    `Manin.Contact62.grid_laws,
    `Manin.Contact62.grid_marginal,
    `Manin.Contact62.grid_raw_law,
    `Manin.Contact62.joint_laws,
    `Manin.Contact62.prime_marginal,
    `Manin.Contact62.raw_marginal,
    `Manin.Contact62.raw_nonneg,
    `Manin.Contact62.raw_one,
    `Manin.Contact62.raw_product,
    `Manin.Contact62.slot_laws,
    `Manin.Contact62.slot_prime_laws,
    `Manin.Contact62.slot_product,
    `Manin.Contact62.slot_raw_law,
    `Manin.hom_qcc_anticanonical,
    `Manin.hom_qcc_basis,
    `Manin.hom_qcc_bidegrees,
    `Manin.hom_qcc_change,
    `Manin.hom_qcc_class,
    `Manin.hom_qcc_coordinates,
    `Manin.hom_qcc_data_cocycle,
    `Manin.hom_qcc_derivative,
    `Manin.hom_qcc_det,
    `Manin.hom_qcc_diff,
    `Manin.hom_qcc_evaluation,
    `Manin.hom_qcc_form_change,
    `Manin.hom_qcc_form_ne_zero,
    `Manin.hom_qcc_height,
    `Manin.hom_qcc_jac,
    `Manin.hom_qcc_jacobian,
    `Manin.hom_qcc_orientation_delta,
    `Manin.hom_qcc_orientation_map,
    `Manin.hom_qcc_orientation_unit,
    `Manin.hom_qcc_pair,
    `Manin.hom_qcc_ratio,
    `Manin.hom_qcc_slope,
    `Manin.hom_qcc_subsheaf,
    `Manin.hom_qcc_volume_glue,
    `Manin.hom_qcc_volume_ne_zero,
    `Manin.hom_qcm_anti,
    `Manin.hom_qcm_anti_change,
    `Manin.hom_qcm_anti_glue,
    `Manin.hom_qcm_chart,
    `Manin.hom_qcm_coeff_change,
    `Manin.hom_qcm_coeff_ne,
    `Manin.hom_qcm_density,
    `Manin.hom_qcm_density_change,
    `Manin.hom_qcm_diagonal,
    `Manin.hom_qcm_diagonal_change,
    `Manin.hom_qcm_diagonal_zero,
    `Manin.hom_qcm_dual,
    `Manin.hom_qcm_evaluated,
    `Manin.hom_qcm_evaluation,
    `Manin.hom_qcm_finite,
    `Manin.hom_qcm_form,
    `Manin.hom_qcm_frames,
    `Manin.hom_qcm_height,
    `Manin.hom_qcm_isometry,
    `Manin.hom_qcm_j_abs,
    `Manin.hom_qcm_j_ne,
    `Manin.hom_qcm_jacobian,
    `Manin.hom_qcm_local_change,
    `Manin.hom_qcm_log,
    `Manin.hom_qcm_matrix,
    `Manin.hom_qcm_norm_change,
    `Manin.hom_qcm_number_field,
    `Manin.hom_qcm_pairing,
    `Manin.hom_qcm_place,
    `Manin.hom_qcm_product_formula,
    `Manin.hom_qcm_rescale,
    `Manin.hom_qcm_section,
    `Manin.hom_qcm_sigma,
    `Manin.hom_qcm_sign,
    `Manin.hom_qcm_square_change,
    `Manin.hom_qcm_square_section,
    `Manin.hom_qcm_t_ne,
    `Manin.hom_qcm_top_change,
    `Manin.hom_qcm_twist,
    `Manin.hom_qcm_volume,
    `Manin.hom_qcm_volume_glue,
    `Manin.hom_qcm_weight_change,
    `Manin.hom_qcm_weight_pos,
    `Manin.homQhnDualHaar,
    `Manin.homQhnFactorFinite,
    `Manin.homQhnFactorSigma,
    `Manin.homQhnGroupInvariant,
    `Manin.homQhnGroupSigma,
    `Manin.homQhnTorusInvariant,
    `Manin.homQhnTorusSigma,
    `Manin.homQhnUnitsInv,
    `Manin.homQhnUnitsMul,
    `Manin.hom_qhn_act_coord,
    `Manin.hom_qhn_act_measurable,
    `Manin.hom_qhn_adelic,
    `Manin.hom_qhn_adelic_act_measurable,
    `Manin.hom_qhn_adelic_fiber,
    `Manin.hom_qhn_box,
    `Manin.hom_qhn_box_mass,
    `Manin.hom_qhn_box_measurable,
    `Manin.hom_qhn_compare,
    `Manin.hom_qhn_complex_isometry,
    `Manin.hom_qhn_constant,
    `Manin.hom_qhn_convergent,
    `Manin.hom_qhn_convergent_all,
    `Manin.hom_qhn_density_cancel,
    `Manin.hom_qhn_diag_ne,
    `Manin.hom_qhn_different_finite,
    `Manin.hom_qhn_different_ne,
    `Manin.hom_qhn_different_pos,
    `Manin.hom_qhn_dual_complex,
    `Manin.hom_qhn_dual_real,
    `Manin.hom_qhn_dual_values,
    `Manin.hom_qhn_dual_vol,
    `Manin.hom_qhn_dual_vol_ne,
    `Manin.hom_qhn_entries_eq,
    `Manin.hom_qhn_entries_measurable,
    `Manin.hom_qhn_entries_val,
    `Manin.hom_qhn_euler,
    `Manin.hom_qhn_exists,
    `Manin.hom_qhn_exponent_measurable,
    `Manin.hom_qhn_exponent_sum,
    `Manin.hom_qhn_exponent_torus,
    `Manin.hom_qhn_factor_ne,
    `Manin.hom_qhn_fiber,
    `Manin.hom_qhn_fiber_mass,
    `Manin.hom_qhn_finite_gap,
    `Manin.hom_qhn_finite_masses,
    `Manin.hom_qhn_finite_residue,
    `Manin.hom_qhn_finite_ultra,
    `Manin.hom_qhn_glue,
    `Manin.hom_qhn_group_coordinates,
    `Manin.hom_qhn_group_integral_measurable,
    `Manin.hom_qhn_group_lintegral,
    `Manin.hom_qhn_group_mass,
    `Manin.hom_qhn_group_set,
    `Manin.hom_qhn_haar_symm,
    `Manin.hom_qhn_infinite_mem,
    `Manin.hom_qhn_infinite_ultra,
    `Manin.hom_qhn_inner_one,
    `Manin.hom_qhn_integral_chart,
    `Manin.hom_qhn_integral_split,
    `Manin.hom_qhn_inv_measurable,
    `Manin.hom_qhn_invariant,
    `Manin.hom_qhn_invert,
    `Manin.hom_qhn_kernel,
    `Manin.hom_qhn_kernel_lintegral,
    `Manin.hom_qhn_kernel_proj_measurable,
    `Manin.hom_qhn_le_measurable,
    `Manin.hom_qhn_lift_act,
    `Manin.hom_qhn_lift_integral,
    `Manin.hom_qhn_lift_measurable,
    `Manin.hom_qhn_line_mass,
    `Manin.hom_qhn_local,
    `Manin.hom_qhn_local_masses,
    `Manin.hom_qhn_log_finite,
    `Manin.hom_qhn_log_measurable,
    `Manin.hom_qhn_log_shift,
    `Manin.hom_qhn_lt_measurable,
    `Manin.hom_qhn_map_symm,
    `Manin.hom_qhn_mass,
    `Manin.hom_qhn_mass_product,
    `Manin.hom_qhn_norm_one_lt,
    `Manin.hom_qhn_normalized,
    `Manin.hom_qhn_nu_metric,
    `Manin.hom_qhn_number_field,
    `Manin.hom_qhn_of_rmj,
    `Manin.hom_qhn_outer,
    `Manin.hom_qhn_pi_density,
    `Manin.hom_qhn_pi_prod,
    `Manin.hom_qhn_pi_smul,
    `Manin.hom_qhn_places_abs,
    `Manin.hom_qhn_prod_smul,
    `Manin.hom_qhn_product_disintegration,
    `Manin.hom_qhn_product_map,
    `Manin.hom_qhn_quadric_mass,
    `Manin.hom_qhn_rational,
    `Manin.layerUTNChar,
    `Manin.hom_qnr_exists_unique,
    `Manin.hom_qnr_from_unitary,
    `Manin.hom_qnr_group,
    `Manin.hom_qnr_iff,
    `Manin.hom_qnr_limit,
    `Manin.hom_qnr_norm,
    `Manin.hom_qnr_positive,
    `Manin.hom_qnr_rat,
    `Manin.hom_qnr_rat_coefficient,
    `Manin.hom_qnr_regularize,
    `Manin.hom_qnr_residue,
    `Manin.hom_qnr_series,
    `Manin.hom_qnr_unitary,
    `Manin.homQgcModule,
    `Manin.homQgcSmul,
    `Manin.hom_qgc_affine_square,
    `Manin.hom_qgc_apply,
    `Manin.hom_qgc_balance,
    `Manin.hom_qgc_basis,
    `Manin.hom_qgc_change,
    `Manin.hom_qgc_chart_square,
    `Manin.hom_qgc_comp,
    `Manin.hom_qgc_coord,
    `Manin.hom_qgc_cover,
    `Manin.hom_qgc_den,
    `Manin.hom_qgc_diagonal,
    `Manin.hom_qgc_duality_add,
    `Manin.hom_qgc_duality_mul,
    `Manin.hom_qgc_duality_res,
    `Manin.hom_qgc_equation,
    `Manin.hom_qgc_eval_map,
    `Manin.hom_qgc_eval_res,
    `Manin.hom_qgc_face,
    `Manin.hom_qgc_face_ideal,
    `Manin.hom_qgc_face_pair,
    `Manin.hom_qgc_face_range,
    `Manin.hom_qgc_face_triple,
    `Manin.hom_qgc_family_apply,
    `Manin.hom_qgc_frac,
    `Manin.hom_qgc_global_app,
    `Manin.hom_qgc_glue,
    `Manin.hom_qgc_id,
    `Manin.hom_qgc_iso_local,
    `Manin.hom_qgc_jacobian,
    `Manin.hom_qgc_lift,
    `Manin.hom_qgc_loc_square,
    `Manin.hom_qgc_local_res,
    `Manin.hom_qgc_mono,
    `Manin.hom_qgc_multiply,
    `Manin.hom_qgc_multiply_overlap,
    `Manin.hom_qgc_multiply_res,
    `Manin.hom_qgc_pair_chart,
    `Manin.hom_qgc_pair_exists,
    `Manin.hom_qgc_pair_res,
    `Manin.hom_qgc_pair_value,
    `Manin.hom_qgc_product,
    `Manin.hom_qgc_regular,
    `Manin.hom_qgc_restrict_square,
    `Manin.hom_qgc_sign,
    `Manin.hom_qgc_smul,
    `Manin.hom_qgc_square,
    `Manin.hom_qgc_square_apply,
    `Manin.hom_qgc_square_ideal,
    `Manin.hom_qgc_test,
    `Manin.hom_qgc_triple_frame,
    `Manin.hom_qgc_triple_open,
    `Manin.hom_qgc_triv_app,
    `Manin.hom_qgc_union,
    `Manin.hom_qgc_value_res,
    `Manin.homQgpGroup,
    `Manin.homQgpPairOpen,
    `Manin.homQgpTripleOpen,
    `Manin.hom_qgp_affine,
    `Manin.hom_qgp_basis,
    `Manin.hom_qgp_bijective,
    `Manin.hom_qgp_bundle,
    `Manin.hom_qgp_coeff,
    `Manin.hom_qgp_comp,
    `Manin.hom_qgp_cover,
    `Manin.hom_qgp_cover_res,
    `Manin.hom_qgp_cycle_iff,
    `Manin.hom_qgp_cycle_mul,
    `Manin.hom_qgp_degrees,
    `Manin.hom_qgp_diag,
    `Manin.hom_qgp_diag_coord,
    `Manin.hom_qgp_encode_res,
    `Manin.hom_qgp_equiv,
    `Manin.hom_qgp_eval_res,
    `Manin.hom_qgp_gauge,
    `Manin.hom_qgp_inv,
    `Manin.hom_qgp_left,
    `Manin.hom_qgp_matches,
    `Manin.hom_qgp_mul,
    `Manin.hom_qgp_nat,
    `Manin.hom_qgp_off_diagonal,
    `Manin.hom_qgp_pair,
    `Manin.hom_qgp_pre,
    `Manin.hom_qgp_product_res,
    `Manin.hom_qgp_pull_res,
    `Manin.hom_qgp_range,
    `Manin.hom_qgp_rank,
    `Manin.hom_qgp_read,
    `Manin.hom_qgp_refl,
    `Manin.hom_qgp_right,
    `Manin.hom_qgp_roundtrip,
    `Manin.hom_qgp_row,
    `Manin.hom_qgp_section,
    `Manin.hom_qgp_sheaf_matches,
    `Manin.hom_qgp_tensor,
    `Manin.hom_qgp_tensor_overlap,
    `Manin.hom_qgp_trans,
    `Manin.hom_qgp_transition,
    `Manin.hom_qgp_triple,
    `Manin.hom_qgp_uniq,
    `Manin.hom_qgp_unique,
    `Manin.hom_qgp_unit,
    `Manin.hom_qgp_unit_res,
    `Manin.layerBand_diff_pow,
    `Manin.layerBand_exp,
    `Manin.layerBand_exp_diff,
    `Manin.layerBand_exp_reflect,
    `Manin.layerBand_geom,
    `Manin.layerBand_induction,
    `Manin.layerBand_inv,
    `Manin.layerBand_le,
    `Manin.layerBand_mul,
    `Manin.layerBand_nil,
    `Manin.layerBand_one,
    `Manin.layerBand_pow,
    `Manin.layerBand_rat,
    `Manin.layerBand_std,
    `Manin.layerBand_zero,
    `Manin.layerLR_apply,
    `Manin.layerLR_congr,
    `Manin.layerLR_product,
    `Manin.layerLR_tail,
    `Manin.layerUM_band,
    `Manin.layerUM_comm,
    `Manin.layerUM_inj,
    `Manin.layerUM_mk_eq,
    `Manin.layerUM_mul,
    `Manin.layerUM_one,
    `Manin.layerUM_ratio,
    `Manin.layerUM_zero,
    `Manin.layerUTNE_val,
    `Manin.layerUTN_aeval,
    `Manin.layerUTN_approx,
    `Manin.layerUTN_bch,
    `Manin.layerUTN_bracket,
    `Manin.layerUTN_coeff_band,
    `Manin.layerUTN_coeff_lie,
    `Manin.layerUTN_coeff_tensor,
    `Manin.layerUTN_coeff_tmul,
    `Manin.layerUTN_decomp,
    `Manin.layerUTN_exp_bijective,
    `Manin.layerUTN_exp_log,
    `Manin.layerUTN_exp_val,
    `Manin.layerUTN_finite_bch,
    `Manin.layerUTN_gle,
    `Manin.layerUTN_group_depth,
    `Manin.layerUTN_group_series,
    `Manin.layerUTN_hU,
    `Manin.layerUTN_hb,
    `Manin.layerUTN_hh,
    `Manin.layerUTN_hi,
    `Manin.layerUTN_hpoly,
    `Manin.layerUTN_integral_iff,
    `Manin.layerUTN_integral_line,
    `Manin.layerUTN_leading,
    `Manin.layerUTN_lie_depth,
    `Manin.layerUTN_lie_nilpotent,
    `Manin.layerUTN_lie_series,
    `Manin.layerUTN_line_add,
    `Manin.layerUTN_line_pow,
    `Manin.layerUTN_local_bch,
    `Manin.layerUTN_local_line,
    `Manin.layerUTN_log_degree,
    `Manin.layerUTN_log_exp,
    `Manin.layerUTN_log_inv,
    `Manin.layerUTN_log_series,
    `Manin.layerUTN_nilpotent,
    `Manin.layerUTN_poly_exp,
    `Manin.layerUTN_poly_log,
    `Manin.layerUTN_shallow,
    `Manin.layerUTN_standard,
    `Manin.layerUTN_tensor_bijective,
    `Manin.layerUTN_tensor_line,
    `Manin.layerUTN_transfer_series,
    `Manin.layerUTN_transvection,
    `Manin.pgl2_cusp_affine_match_mass_le,
    `Manin.pgl2_cusp_affine_matches_card_le_one,
    `Manin.pgl2_cusp_affine_matches_empty,
    `Manin.homQgcGlobal,
    `Manin.homQgpEquiv,
    `Manin.homQgpIntrinsicDegree,
    `Manin.stiefel_upper_action_end_weights,
    `Manin.stiefel_upper_column_last,
    `Manin.stiefel_upper_inverse_last,
    `Manin.stiefel_upper_row_first,
    `Manin.pgl2_cusp_counted_divisor_sum_log_bound,
    `Manin.pgl2_cusp_disk_mem_candidates,
    `Manin.pgl2_cusp_divisible_pairs_bound,
    `Manin.pgl2_cusp_divisible_pairs_bound_all,
    `Manin.pgl2_cusp_divisible_pairs_bound_real,
    `Manin.pgl2_cusp_divisible_pairs_empty,
    `Manin.pgl2_cusp_divisor_reciprocal_le,
    `Manin.pgl2_cusp_divisor_sum_log_bound,
    `Manin.pgl2_cusp_int_abs_le_floor,
    `Manin.pgl2_cusp_model_candidate_count,
    `Manin.pgl2_cusp_model_candidate_count_real,
    `Manin.pgl2_cusp_no_short_vertical_real,
    `Manin.pgl2_cusp_product_dvd,
    `Manin.pgl2_cusp_quotient_pairs_bound,
    `Manin.pgl2_cusp_quotient_pairs_bound_nat,
    `Manin.pgl2_cusp_quotient_pairs_card,
    `Manin.hom_qpi_apply,
    `Manin.hom_qpi_base,
    `Manin.hom_qpi_base_change,
    `Manin.hom_qpi_basis,
    `Manin.hom_qpi_bijective,
    `Manin.hom_qpi_change,
    `Manin.hom_qpi_chart_frame,
    `Manin.hom_qpi_chart_image,
    `Manin.hom_qpi_cocycle,
    `Manin.hom_qpi_compare,
    `Manin.hom_qpi_compatible,
    `Manin.hom_qpi_cover,
    `Manin.hom_qpi_cross,
    `Manin.hom_qpi_cycle_iff,
    `Manin.hom_qpi_degrees,
    `Manin.hom_qpi_detect,
    `Manin.hom_qpi_diagonal,
    `Manin.hom_qpi_diagonal_kernel,
    `Manin.hom_qpi_dual,
    `Manin.hom_qpi_embedding,
    `Manin.hom_qpi_eq_value,
    `Manin.hom_qpi_eval,
    `Manin.hom_qpi_factor,
    `Manin.hom_qpi_frame,
    `Manin.hom_qpi_image,
    `Manin.hom_qpi_independent,
    `Manin.hom_qpi_injective,
    `Manin.hom_qpi_iso,
    `Manin.hom_qpi_ker,
    `Manin.hom_qpi_kernel,
    `Manin.hom_qpi_lift,
    `Manin.hom_qpi_line,
    `Manin.hom_qpi_onto,
    `Manin.hom_qpi_ratio,
    `Manin.hom_qpi_res,
    `Manin.hom_qpi_restrict,
    `Manin.hom_qpi_row_one,
    `Manin.hom_qpi_row_value,
    `Manin.hom_qpi_scalar,
    `Manin.hom_qpi_scale,
    `Manin.hom_qpi_square,
    `Manin.hom_qpi_tensor,
    `Manin.hom_qpi_transition,
    `Manin.hom_qpi_transport,
    `Manin.hom_qpi_unit_injective,
    `Manin.hom_qsm_action,
    `Manin.hom_qsm_base,
    `Manin.hom_qsm_base_aux,
    `Manin.hom_qsm_cancel,
    `Manin.hom_qsm_change,
    `Manin.hom_qsm_coeff,
    `Manin.hom_qsm_comp,
    `Manin.hom_qsm_coord,
    `Manin.hom_qsm_derivative,
    `Manin.hom_qsm_diagonal_action,
    `Manin.hom_qsm_eq,
    `Manin.hom_qsm_equivariant,
    `Manin.hom_qsm_finite,
    `Manin.hom_qsm_finite_place,
    `Manin.hom_qsm_glue,
    `Manin.hom_qsm_height,
    `Manin.hom_qsm_identity,
    `Manin.hom_qsm_integral,
    `Manin.hom_qsm_integral_row,
    `Manin.hom_qsm_invariant,
    `Manin.hom_qsm_isometry,
    `Manin.hom_qsm_isometry_of_sign,
    `Manin.hom_qsm_jac,
    `Manin.hom_qsm_jac_action,
    `Manin.hom_qsm_linear,
    `Manin.hom_qsm_local,
    `Manin.hom_qsm_maps,
    `Manin.hom_qsm_matrix,
    `Manin.hom_qsm_max,
    `Manin.hom_qsm_minor,
    `Manin.hom_qsm_mobius,
    `Manin.hom_qsm_norm,
    `Manin.hom_qsm_norm_glue,
    `Manin.hom_qsm_number_field,
    `Manin.hom_qsm_one,
    `Manin.hom_qsm_pair,
    `Manin.hom_qsm_place,
    `Manin.hom_qsm_point,
    `Manin.hom_qsm_point_scale,
    `Manin.hom_qsm_product,
    `Manin.hom_qsm_regular,
    `Manin.hom_qsm_regular_change,
    `Manin.hom_qsm_rescale,
    `Manin.hom_qsm_restrict,
    `Manin.hom_qsm_rows,
    `Manin.hom_qsm_section,
    `Manin.hom_qsm_sheaf,
    `Manin.hom_qsm_sign,
    `Manin.hom_qsm_sign_inv,
    `Manin.hom_qsm_square,
    `Manin.hom_qsm_tensor,
    `Manin.hom_qsm_translated,
    `Manin.hom_qsm_twist,
    `Manin.hom_qsm_unit,
    `Manin.hom_qsm_vector,
    `Manin.hom_qsm_weight,
    `Manin.layer_annihilator_cofinite,
    `Manin.layer_different_exceptional_finite,
    `Manin.layer_integral_annihilated,
    `Manin.layer_no_unit,
    `Manin.layer_separation_iff,
    `Manin.layer_separation_iff_one,
    `Manin.layer_trace_conductor,
    `Manin.layer_trace_localLayer,
    `Manin.layer_diff_dual,
    `Manin.layer_different_completion,
    `Manin.layer_different_eq,
    `Manin.layer_different_extension,
    `Manin.layer_different_localize,
    `Manin.layer_different_reverse,
    `Manin.layer_different_set,
    `Manin.layer_dual_local,
    `Manin.layer_dual_mem,
    `Manin.layer_fraction_limit,
    `Manin.layer_fraction_mul,
    `Manin.layer_fraction_square,
    `Manin.layer_fraction_sum,
    `Manin.layer_hdiff,
    `Manin.layer_integer_dense,
    `Manin.layer_integral_approx,
    `Manin.layer_integral_of_coordinates,
    `Manin.layer_integral_of_defect,
    `Manin.layer_invert,
    `Manin.layer_local_expansion,
    `Manin.layer_local_expansion_aux,
    `Manin.layer_local_factor,
    `Manin.layer_orthogonal,
    `Manin.layer_projector,
    `Manin.layer_trace_approx,
    `Manin.layer_trace_dual,
    `Manin.layer_trace_square_approx,
    `Manin.layer_unit_denominator,
    `Manin.LayerUT.ext,
    `Manin.LayerUT.ext_iff,
    `Manin.layerUTGroup,
    `Manin.layerUTLieAlgebra,
    `Manin.layerUTLieRing,
    `Manin.layerUT_aeval,
    `Manin.layerUT_class_two,
    `Manin.layerUT_coefficients,
    `Manin.layerUT_cofinite,
    `Manin.layerUT_commutator,
    `Manin.layerUT_decompose,
    `Manin.layerUT_derived,
    `Manin.layerUT_detects,
    `Manin.layerUT_exp_log,
    `Manin.layerUT_group_class_two,
    `Manin.layerUT_group_derived,
    `Manin.layerUT_hU,
    `Manin.layerUT_hb,
    `Manin.layerUT_hh,
    `Manin.layerUT_hi,
    `Manin.layerUT_hpoly,
    `Manin.layerUT_integral_iff,
    `Manin.layerUT_integral_line,
    `Manin.layerUT_inv,
    `Manin.layerUT_lie,
    `Manin.layerUT_lie_mat,
    `Manin.layerUT_line_add,
    `Manin.layerUT_local_bch,
    `Manin.layerUT_local_inv,
    `Manin.layerUT_local_line,
    `Manin.layerUT_local_log_bijective,
    `Manin.layerUT_local_series,
    `Manin.layerUT_log_commutator,
    `Manin.layerUT_log_derived,
    `Manin.layerUT_log_exp,
    `Manin.layerUT_log_inv,
    `Manin.layerUT_log_mul,
    `Manin.layerUT_log_series,
    `Manin.layerUT_mat_exp,
    `Manin.layerUT_mat_injective,
    `Manin.layerUT_mat_inverse,
    `Manin.layerUT_mat_log,
    `Manin.layerUT_mat_mul,
    `Manin.layerUT_mat_one,
    `Manin.layerUT_matrix_iff,
    `Manin.layerUT_mul,
    `Manin.layerUT_nilpotent,
    `Manin.layerUT_noncommutative,
    `Manin.layerUT_one,
    `Manin.layerUT_standard,
    `Manin.layerUT_tensor_injective,
    `Manin.layerUT_tensor_lie,
    `Manin.layerUT_tensor_line,
    `Manin.layerUT_tensor_surjective,
    `Manin.hom_qhn_euler_ennreal,
    `Manin.hom_qhn_euler_factor,
    `Manin.hom_qhn_euler_series,
    `Manin.hom_qhn_euler_voight_series,
    `Manin.hom_qhn_geometric_expansion,
    `Manin.hom_qhn_hasSum_euler,
    `Manin.hom_qhn_multipliable,
    `Manin.hom_qhn_prime_norm,
    `Manin.hom_qhn_residue_from_voight,
    `Manin.hom_qhn_residue_voight_value,
    `Manin.hom_qhn_voight_summable,
    `Manin.hom_qcs_anti,
    `Manin.hom_qcs_anti_change,
    `Manin.hom_qcs_basis,
    `Manin.hom_qcs_basis_of_equiv,
    `Manin.hom_qcs_cartier,
    `Manin.hom_qcs_cartier_change,
    `Manin.hom_qcs_common,
    `Manin.hom_qcs_compare,
    `Manin.hom_qcs_derivative,
    `Manin.hom_qcs_dual_frame,
    `Manin.hom_qcs_eps,
    `Manin.hom_qcs_eps_map,
    `Manin.hom_qcs_equiv,
    `Manin.hom_qcs_frame,
    `Manin.hom_qcs_ideal,
    `Manin.hom_qcs_ideal_frame,
    `Manin.hom_qcs_inverse_derivative,
    `Manin.hom_qcs_jac_val,
    `Manin.hom_qcs_local_frame,
    `Manin.hom_qcs_nonzero,
    `Manin.hom_qcs_overlap_frame,
    `Manin.hom_qcs_overlap_sheaf,
    `Manin.hom_qcs_pair_eq,
    `Manin.hom_qcs_rational_cartier,
    `Manin.hom_qcs_rational_frame,
    `Manin.hom_qcs_regular_change,
    `Manin.hom_qcs_res,
    `Manin.hom_qcs_section_inv,
    `Manin.hom_qcs_sheaf_eq,
    `Manin.hom_qcs_top,
    `Manin.hom_qcs_two_coordinates,
    `Manin.hom_qcs_wedge_basis,
    `Manin.hom_qcs_wedge_smul,
    `Manin.layer_annihilator,
    `Manin.layer_base_integral,
    `Manin.layer_character_continuous,
    `Manin.layer_character_kernel,
    `Manin.layer_character_nontrivial,
    `Manin.layer_character_norm,
    `Manin.layer_character_sign,
    `Manin.layer_codifferent_inverse,
    `Manin.layer_conductor_of_different,
    `Manin.layer_dense,
    `Manin.layer_htate,
    `Manin.layer_int_extension,
    `Manin.layer_padic_continuous,
    `Manin.layer_padic_exists,
    `Manin.layer_padic_extension,
    `Manin.layer_polar_polar,
    `Manin.layer_rat_bound,
    `Manin.layer_spans,
    `Manin.layer_trace_continuous,
    `Manin.layer_v_norm,
    `Manin.layer_v_prime,
    `Manin.layer_v_step,
    `Manin.hom_qbo_adelic_bijective,
    `Manin.hom_qbo_adelic_orbit,
    `Manin.hom_qbo_adelic_transitive,
    `Manin.hom_qbo_brauer,
    `Manin.hom_qbo_character_zero,
    `Manin.hom_qbo_comparison_iff,
    `Manin.hom_qbo_completion_char,
    `Manin.hom_qbo_diag,
    `Manin.hom_qbo_emb,
    `Manin.hom_qbo_emb_exists,
    `Manin.hom_qbo_entry_smooth,
    `Manin.hom_qbo_eval,
    `Manin.hom_qbo_eval_sum,
    `Manin.hom_qbo_finite_level,
    `Manin.hom_qbo_fixed_entry,
    `Manin.hom_qbo_fourier,
    `Manin.hom_qbo_fourier_iff,
    `Manin.hom_qbo_galois,
    `Manin.hom_qbo_hasse,
    `Manin.hom_qbo_hilbert,
    `Manin.hom_qbo_index,
    `Manin.hom_qbo_integral,
    `Manin.hom_qbo_integral_lift,
    `Manin.hom_qbo_integral_transitive,
    `Manin.hom_qbo_kernel,
    `Manin.hom_qbo_laurent_domain,
    `Manin.hom_qbo_laurent_pid,
    `Manin.hom_qbo_left_right,
    `Manin.hom_qbo_local_point,
    `Manin.hom_qbo_mass_iff,
    `Manin.hom_qbo_mat_ext,
    `Manin.hom_qbo_mat_mul,
    `Manin.hom_qbo_mat_one,
    `Manin.hom_qbo_noether,
    `Manin.hom_qbo_nonsplit,
    `Manin.hom_qbo_number_field,
    `Manin.hom_qbo_number_field_orbits,
    `Manin.hom_qbo_one_orbit,
    `Manin.hom_qbo_orbit_set,
    `Manin.hom_qbo_pairing,
    `Manin.hom_qbo_pairing_iff,
    `Manin.hom_qbo_pic_trivial,
    `Manin.hom_qbo_places,
    `Manin.hom_qbo_point_injective,
    `Manin.hom_qbo_point_orbit,
    `Manin.hom_qbo_point_surjective,
    `Manin.hom_qbo_pt_ext,
    `Manin.hom_qbo_pt_smul_apply,
    `Manin.hom_qbo_rat_act,
    `Manin.hom_qbo_rat_fixed,
    `Manin.hom_qbo_rat_surjective,
    `Manin.hom_qbo_restrict,
    `Manin.hom_qbo_restrict_continuous,
    `Manin.hom_qbo_restrict_exists,
    `Manin.hom_qbo_sl_smooth,
    `Manin.hom_qbo_smul_apply,
    `Manin.hom_qbo_space_point,
    `Manin.hom_qbo_stabilizer_torus,
    `Manin.hom_qbo_stabilizer_trivial,
    `Manin.hom_qbo_torus_smul,
    `Manin.hom_qbo_units_mem,
    `Manin.hom_qsc_affine_product,
    `Manin.hom_qsc_base_change,
    `Manin.hom_qsc_clear,
    `Manin.hom_qsc_closed,
    `Manin.hom_qsc_comp,
    `Manin.hom_qsc_cycle,
    `Manin.hom_qsc_den,
    `Manin.hom_qsc_diagonal_range,
    `Manin.hom_qsc_equation,
    `Manin.hom_qsc_glue_face,
    `Manin.hom_qsc_id,
    `Manin.hom_qsc_inv,
    `Manin.hom_qsc_kernel,
    `Manin.hom_qsc_localization,
    `Manin.hom_qsc_map_kernel,
    `Manin.hom_qsc_model_equation,
    `Manin.hom_qsc_natural,
    `Manin.hom_qsc_of_clear,
    `Manin.hom_qsc_open,
    `Manin.hom_qsc_open_of_loc,
    `Manin.hom_qsc_overlap_kernel,
    `Manin.hom_qsc_pair,
    `Manin.hom_qsc_polynomial,
    `Manin.hom_qsc_product_lift,
    `Manin.hom_qsc_pullback,
    `Manin.hom_qsc_restrict_equation,
    `Manin.hom_qsc_rotate_le,
    `Manin.hom_qsc_sections,
    `Manin.hom_qsc_self,
    `Manin.hom_qsc_square,
    `Manin.hom_qsc_third,
    `Manin.hom_qsc_transition,
    `Manin.hom_qsc_triple,
    `Manin.homQpcChartOpen,
    `Manin.hom_qpc_affine_product,
    `Manin.hom_qpc_away_base,
    `Manin.hom_qpc_basic_pullback,
    `Manin.hom_qpc_basic_triple,
    `Manin.hom_qpc_chart_base,
    `Manin.hom_qpc_chart_cover,
    `Manin.hom_qpc_chart_eq,
    `Manin.hom_qpc_chart_range,
    `Manin.hom_qpc_coeff,
    `Manin.hom_qpc_cover,
    `Manin.hom_qpc_deg,
    `Manin.hom_qpc_dehom_coeff,
    `Manin.hom_qpc_dehom_mul,
    `Manin.hom_qpc_dehom_t,
    `Manin.hom_qpc_den,
    `Manin.hom_qpc_equiv_x,
    `Manin.hom_qpc_eval_c,
    `Manin.hom_qpc_eval_x,
    `Manin.hom_qpc_fraction,
    `Manin.hom_qpc_inverse,
    `Manin.hom_qpc_irrelevant_le,
    `Manin.hom_qpc_left,
    `Manin.hom_qpc_local_poly,
    `Manin.hom_qpc_localization_left,
    `Manin.hom_qpc_localization_right,
    `Manin.hom_qpc_poly_coeff,
    `Manin.hom_qpc_poly_inverse,
    `Manin.hom_qpc_poly_left,
    `Manin.hom_qpc_poly_pullback,
    `Manin.hom_qpc_poly_right,
    `Manin.hom_qpc_pullback,
    `Manin.hom_qpc_ratio,
    `Manin.hom_qpc_reconstruct,
    `Manin.hom_qpc_restrict_twice,
    `Manin.hom_qpc_right,
    `Manin.hom_qpc_scale,
    `Manin.hom_qpc_self,
    `Manin.hom_qpc_sub_self,
    `Manin.hom_qpc_triple,
    `Manin.hom_qpc_triple_pullback,
    `Manin.hom_qpc_u_eval,
    `Manin.hom_qpc_u_t,
    `Manin.hom_qpc_v_eval,
    `Manin.hom_qpc_v_t,
    `Manin.hom_qpc_zero_val,
    `Manin.homQpsChartOpen,
    `Manin.hom_qps_base_local,
    `Manin.hom_qps_chart_base,
    `Manin.hom_qps_chart_lift,
    `Manin.hom_qps_common,
    `Manin.hom_qps_compat,
    `Manin.hom_qps_compat_u,
    `Manin.hom_qps_compat_v,
    `Manin.hom_qps_coordinate,
    `Manin.hom_qps_cover,
    `Manin.hom_qps_cover_one,
    `Manin.hom_qps_diag_closed,
    `Manin.hom_qps_diag_eq_zero,
    `Manin.hom_qps_diag_factor,
    `Manin.hom_qps_diag_kernel,
    `Manin.hom_qps_diag_quotient_mk,
    `Manin.hom_qps_diag_surjective,
    `Manin.hom_qps_diag_u,
    `Manin.hom_qps_diag_v,
    `Manin.hom_qps_diagonal,
    `Manin.hom_qps_diagonal_square,
    `Manin.hom_qps_equation_iff,
    `Manin.hom_qps_exists,
    `Manin.hom_qps_extend,
    `Manin.hom_qps_fst,
    `Manin.hom_qps_glue,
    `Manin.hom_qps_glue_compat,
    `Manin.hom_qps_glued_diagonal,
    `Manin.hom_qps_intersection,
    `Manin.hom_qps_iso_chart,
    `Manin.hom_qps_iso_range,
    `Manin.hom_qps_lift,
    `Manin.hom_qps_local_surjective,
    `Manin.hom_qps_one_range,
    `Manin.hom_qps_open_map,
    `Manin.hom_qps_over,
    `Manin.hom_qps_pair,
    `Manin.hom_qps_pair_pullback,
    `Manin.hom_qps_pair_range,
    `Manin.hom_qps_product,
    `Manin.hom_qps_range,
    `Manin.hom_qps_res_base,
    `Manin.hom_qps_snd,
    `Manin.hom_qps_triple,
    `Manin.hom_qps_triple_pullback,
    `Manin.hom_qml_adelic_iff_log,
    `Manin.hom_qml_adelic_lift,
    `Manin.hom_qml_adelic_log_apply,
    `Manin.hom_qml_adelic_log_countable,
    `Manin.hom_qml_adelic_pairs,
    `Manin.hom_qml_adelic_section,
    `Manin.hom_qml_adelic_ultra,
    `Manin.hom_qml_arch_scale,
    `Manin.hom_qml_borel,
    `Manin.hom_qml_char_integral,
    `Manin.hom_qml_char_measurable,
    `Manin.hom_qml_char_shift,
    `Manin.hom_qml_char_value,
    `Manin.hom_qml_chart_lift,
    `Manin.hom_qml_charts,
    `Manin.hom_qml_coord_measurable,
    `Manin.hom_qml_coord_shift,
    `Manin.hom_qml_coord_sum,
    `Manin.hom_qml_coord_value,
    `Manin.hom_qml_finite_values,
    `Manin.hom_qml_lift_continuous,
    `Manin.hom_qml_lift_countable,
    `Manin.hom_qml_lift_iff,
    `Manin.hom_qml_lift_iff_log,
    `Manin.hom_qml_lift_of,
    `Manin.hom_qml_local_iff_log,
    `Manin.hom_qml_local_pairs,
    `Manin.hom_qml_local_ultra,
    `Manin.hom_qml_log_apply,
    `Manin.hom_qml_log_countable,
    `Manin.hom_qml_map_lift,
    `Manin.hom_qml_matrix_continuous,
    `Manin.hom_qml_number_field,
    `Manin.hom_qml_number_field_local,
    `Manin.hom_qml_number_field_period,
    `Manin.hom_qml_pair_iff,
    `Manin.hom_qml_pairs_eq,
    `Manin.hom_qml_pairs_measurable,
    `Manin.hom_qml_period_measurable,
    `Manin.hom_qml_row_unit,
    `Manin.hom_qml_translate,
    `Manin.hom_qml_ultra_almost,
    `Manin.hom_qhn_rational_kernel,
    `Manin.hom_qhn_rational_places,
    `Manin.hom_qhn_real_isometry,
    `Manin.hom_qhn_reduce,
    `Manin.hom_qhn_residue_rat,
    `Manin.hom_qhn_residue_unique,
    `Manin.hom_qhn_right_haar,
    `Manin.hom_qhn_scale,
    `Manin.hom_qhn_scaling,
    `Manin.hom_qhn_section_act,
    `Manin.hom_qhn_section_law,
    `Manin.hom_qhn_section_measurable,
    `Manin.hom_qhn_sets_measurable,
    `Manin.hom_qhn_sigma,
    `Manin.hom_qhn_sigmaFinite,
    `Manin.hom_qhn_specified,
    `Manin.hom_qhn_stage_density,
    `Manin.hom_qhn_sub,
    `Manin.hom_qhn_summable,
    `Manin.hom_qhn_tail,
    `Manin.hom_qhn_test_volume,
    `Manin.hom_qhn_torus_act,
    `Manin.hom_qhn_torus_embedding,
    `Manin.hom_qhn_torus_lintegral,
    `Manin.hom_qhn_torus_map_embedding,
    `Manin.hom_qhn_torus_map_measurable,
    `Manin.hom_qhn_torus_mass,
    `Manin.hom_qhn_torus_measurable,
    `Manin.hom_qhn_torus_set,
    `Manin.hom_qhn_torus_shift,
    `Manin.hom_qhn_unique,
    `Manin.hom_qhn_units_embedding,
    `Manin.hom_qhn_units_inv,
    `Manin.hom_qhn_units_measurable,
    `Manin.hom_qhn_vol_ball,
    `Manin.hom_qhn_vol_ne,
    `Manin.hom_qhn_weights,
    `Manin.pgl2BlowupCenter_right,
    `Manin.pgl2BlowupDet_right,
    `Manin.pgl2BlowupQuadric_right,
    `Manin.pgl2BlowupCenter_quadric,
    `Manin.pgl2BlowupChart_det,
    `Manin.pgl2BlowupChart_color,
    `Manin.pgl2BlowupAdjugate_second,
    `Manin.pgl2BlowupChart_adjugate,
    `Manin.pgl2_divisor_relations,
    `Manin.pgl2_color_class,
    `Manin.pgl2_boundary_det,
    `Manin.pgl2_boundary_columns,
    `Manin.pgl2_boundary_injective,
    `Manin.pgl2_boundary_index,
    `Manin.pgl2_picard_model_measure,
    `Manin.pgl2_effective_columns,
    `Manin.pgl2_effective_det,
    `Manin.pgl2_effective_injective,
    `Manin.pgl2_effective_index,
    `Manin.pgl2_boundary_coordinates,
    `Manin.pgl2_color_coordinates,
    `Manin.pgl2_F_coordinates,
    `Manin.pgl2_effective_dual,
    `Manin.pgl2_anticanonical_coordinates,
    `Manin.pgl2_chart_preserving,
    `Manin.pgl2_effective_section,
    `Manin.pgl2_boundary_section,
    `Manin.pgl2_effective_mass,
    `Manin.pgl2_unrestricted_mass,
    `Manin.pgl2_geometric_cone_dual,
    `Manin.pgl2_geometric_slice,
    `Manin.pgl2_geometric_slice_of_cone,
    `Manin.pgl2_geometric_unrestricted,
    `Manin.pgl2_big_picard_unrestricted,
    `Manin.pgl2_big_picard_effective,
    `Manin.pgl2_cusp_vertical,
    `Manin.pgl2_cusp_basis_det,
    `Manin.pgl2_cusp_basis_injective,
    `Manin.pgl2_cusp_basis_index,
    `Manin.pgl2_cusp_basis_range,
    `Manin.pgl2_cusp_basis_first_mem,
    `Manin.pgl2_cusp_basis_second_mem,
    `Manin.pgl2_cusp_no_short_vertical,
    `Manin.pgl2_cusp_affine_line_mass,
    `Manin.pgl2_cusp_affine_line_singleton,
    `Manin.pgl2_cusp_divisor_union_bound,
    `Manin.pgl2_cusp_depth_tail_of_short_tail,
    `Manin.pgl2_cusp_threshold,
    `Manin.stiefel_pairing_action,
    `Manin.stiefel_open_action,
    `Manin.stiefel_diagonal_end_weights,
    `Manin.stiefel_end_weight_span_saturated,
    `Manin.stiefel_primitive_residue_count,
    `Manin.stiefel_primitive_residue_density,
    `Manin.stiefel_remaining_row_count,
    `Manin.stiefel_residue_density,
    `Manin.stiefel_residue_factor_from_counts,
    `Manin.stiefel_local_factor_zero,
    `Manin.stiefel_local_factor_positive,
    `Manin.stiefel_orders_sum_nonnegative,
    `Manin.hom_rep_point,
    `Manin.hom_point_shift,
    `Manin.hom_countable_stabilizer,
    `Manin.hom_local_invariant,
    `Manin.hom_unfold_lintegral,
    `Manin.hom_periodize_toReal,
    `Manin.hom_periodize_measurable,
    `Manin.hom_unfold_complex,
    `Manin.hom_comap_sigmaFinite,
    `Manin.hom_unfold_orbit,
    `Manin.hom_counting_countable,
    `Manin.hom_window_majorant,
    `Manin.hom_bump_majorant,
    `Manin.hom_volume_sigmaFinite,
    `Manin.hom_smoothed_unfolding,
    `Manin.hom_smoothed_identity,
    `Manin.hom_unfolded_comparison,
    `Manin.homModelBorelSpace,
    `Manin.homModelMeasurableMul,
    `Manin.homModelHaarInvariant,
    `Manin.homModelRationalCountable,
    `Manin.homModelBaseSigmaFinite,
    `Manin.hom_model_coord_mul,
    `Manin.hom_model_coord_inv,
    `Manin.hom_model_coord_one,
    `Manin.hom_model_coord_point,
    `Manin.hom_model_coord_injective,
    `Manin.hom_model_coord_measurable,
    `Manin.hom_model_coord_continuous,
    `Manin.hom_model_orbit_cast,
    `Manin.hom_model_orbits,
    `Manin.hom_model_sec_preserving,
    `Manin.hom_model_act_range,
    `Manin.hom_model_domain,
    `Manin.hom_model_map,
    `Manin.hom_model_haar,
    `Manin.hom_model_unfolding,
    `Manin.unitary_mark_final_norm,
    `Manin.unitary_mark_final_box_collision,
    `Manin.unitary_actual_mix_margins,
    `Manin.unitary_actual_mix_cover_margins,
    `Manin.unitary_cyclic_restriction,
    `Manin.unitary_cyclic_restrictions,
    `Manin.unitary_contact_class_eval,
    `Manin.unitary_contact_class_eq,
    `Manin.unitary_contact_class_factor,
    `Manin.unitary_contact_class_box,
    `Manin.hom_character_torsion,
    `Manin.hom_characters_torsionFree,
    `Manin.hom_characters_perfect,
    `Manin.hom_permutation_cocycle,
    `Manin.hom_boundary_injective,
    `Manin.hom_character_bijective,
    `Manin.hom_restrict_surjective,
    `Manin.hom_lifts_exist,
    `Manin.hom_divisor_sum,
    `Manin.hom_restrict_divisor,
    `Manin.hom_restrict_kernel,
    `Manin.hom_family_restrict,
    `Manin.hom_family_independent,
    `Manin.hom_closure_range,
    `Manin.hom_torsion_index,
    `Manin.hom_family_closure,
    `Manin.hom_picard_index,
    `Manin.hom_invariants_torsion,
    `Manin.hom_character_index,
    `Manin.hom_eval_measurable,
    `Manin.hom_lattice_chart,
    `Manin.hom_lattice_split,
    `Manin.hom_index_unique,
    `Manin.hom_lattice_measure_exists,
    `Manin.hom_lattice_measure_basis,
    `Manin.hom_adelic_torsion_index,
    `Manin.hom_adelic_index_one,
    `Manin.hom_adelic_index_groups,
    `Manin.hom_index_trivial_smul,
    `Manin.hom_index_split_sequence,
    `Manin.hom_index_lift_needed,
    `Manin.hom_index_pair_orbit,
    `Manin.hom_index_int_torsion,
    `Manin.hom_index_split_basis,
    `Manin.hom_index_split_example,
    `Manin.hom_index_point_orbit,
    `Manin.hom_index_torsion_sequence,
    `Manin.hom_index_torsion_card,
    `Manin.hom_index_torsion_basis,
    `Manin.hom_index_torsion_example,
    `Manin.hom_index_torsion_measure,
    `Manin.unitary_residue_lift_eq,
    `Manin.unitary_residue_descent,
    `Manin.unitary_residue_characters,
    `Manin.unitary_residue_artin,
    `Manin.unitary_residue_ray_unique,
    `Manin.unitary_residue_ray_characters,
    `Manin.unitary_selected_local_le,
    `Manin.unitary_selected_order,
    `Manin.unitary_selected_locus,
    `Manin.unitary_selected_orthogonality,
    `Manin.unitary_selected_integral,
    `Manin.unitary_selected_limit,
    `Manin.big_picard_measure,
    `Manin.big_picard_slice,
    `Manin.unitary_contact_support,
    `Manin.unitary_contact_parameter,
    `Manin.unitary_contact_prescribed,
    `Manin.unitary_contact_retained_mass,
    `Manin.unitary_contact_box_reindex,
    `Manin.unitary_contact_log_norm,
    `Manin.unitary_contact_whole_box,
    `Manin.unitary_contact_box_exhaustion,
    `Manin.unitary_coarse_fourier_indicator,
    `Manin.unitary_coarse_fourier_mass,
    `Manin.unitary_coarse_fourier_integrable,
    `Manin.unitary_coarse_fourier_integral,
    `Manin.unitary_coarse_fourier_mean,
    `Manin.unitary_coarse_fourier_descend,
    `Manin.unitary_coarse_fourier_pullback,
    `Manin.unitary_coarse_fourier_vanish,
    `Manin.unitary_coarse_fourier_new,
    `Manin.unitary_coarse_fourier_refinement,
    `Manin.hom_char_ext,
    `Manin.hom_char_torsionFree,
    `Manin.hom_move_back,
    `Manin.hom_transport_apply,
    `Manin.hom_character_inner,
    `Manin.hom_transport_canonical,
    `Manin.hom_transport_galois,
    `Manin.hom_transport_back,
    `Manin.hom_fiber_character_exists,
    `Manin.hom_fiber_character_unique,
    `Manin.hom_fiber_transport,
    `Manin.hom_dual_eval_measurable,
    `Manin.hom_dual_measure_exists,
    `Manin.hom_index_det,
    `Manin.hom_dual_family,
    `Manin.hom_dual_basis,
    `Manin.hom_dual_measure_unique,
    `Manin.hom_dual_disintegration,
    `Manin.hom_frames_shift,
    `Manin.hom_adelic_index_infinite,
    `Manin.hom_basis_of_torsion,
    `Manin.hom_conjugate_exists,
    `Manin.hom_lift_characters,
    `Manin.hom_stabilizer_basis,
    `Manin.hom_stabilizer_character_measure,
    `Manin.hom_stabilizer_adelic_measure,
    `Manin.hom_measure_family_det,
    `Manin.hom_measure_family_independent,
    `Manin.hom_measure_lattice_example,
    `Manin.hom_swap_mul_x,
    `Manin.hom_swap_mul_s,
    `Manin.hom_swap_space,
    `Manin.hom_swap_regular,
    `Manin.hom_swap_stab,
    `Manin.hom_swap_char_apply,
    `Manin.hom_swap_char_bijective,
    `Manin.hom_swap_degree_char,
    `Manin.hom_swap_sequence,
    `Manin.hom_swap_torsion,
    `Manin.hom_swap_basis,
    `Manin.hom_swap_bundle,
    `Manin.hom_swap_fiber,
    `Manin.hom_measure_model_example,
    `Manin.HomSwapGroup.ext,
    `Manin.HomSwapGroup.ext_iff,
    `Manin.homDualMeasurable,
    `Manin.homTransportRational,
    `Manin.homUnfoldingOfDual,
    `Manin.hom_rob_full_mem,
    `Manin.hom_rob_stab_mem,
    `Manin.hom_rob_stab_le,
    `Manin.hom_rob_stab_adelic,
    `Manin.hom_rob_act_eq,
    `Manin.hom_rob_stab_conj,
    `Manin.hom_rob_coset_rel,
    `Manin.hom_rob_orbit_equiv,
    `Manin.hom_rob_reps_iff,
    `Manin.hom_rob_rational_orbits,
    `Manin.hom_rob_sum,
    `Manin.hom_rob_sum_complex,
    `Manin.hom_rob_sum_group,
    `Manin.hom_rob_not_summable,
    `Manin.hom_rob_countable_iff,
    `Manin.hom_rob_points_countable,
    `Manin.hom_rob_stab_stable,
    `Manin.hom_rob_move,
    `Manin.hom_rob_mem_stab,
    `Manin.hom_rob_smul_move,
    `Manin.hom_rob_class_eq,
    `Manin.hom_rob_class_range,
    `Manin.hom_rob_class_base,
    `Manin.hom_rob_class_bij,
    `Manin.hom_rob_rep_class,
    `Manin.hom_rob_galois_orbits,
    `Manin.hom_rob_adelic_fiber,
    `Manin.hom_rob_range_smul,
    `Manin.hom_rob_embedded_orbits,
    `Manin.hom_rob_form_smul,
    `Manin.hom_rob_sl_val,
    `Manin.hom_rob_sl_injective,
    `Manin.hom_rob_real_equi,
    `Manin.hom_rob_form_primes,
    `Manin.hom_rob_forms_infinite,
    `Manin.hom_rob_forms_stab,
    `Manin.hom_rob_forms_example,
    `Manin.hom_rob_squares_example,
    `Manin.hom_rob_units_injective,
    `Manin.hom_rob_squares_orbits,
    `Manin.hom_ohc_abs_pos,
    `Manin.hom_ohc_log_finite,
    `Manin.hom_ohc_product_log,
    `Manin.hom_ohc_sum_smul,
    `Manin.hom_ohc_log_smul,
    `Manin.hom_ohc_log_fiber,
    `Manin.hom_ohc_log_act,
    `Manin.hom_ohc_height_eq,
    `Manin.hom_ohc_height_orbit,
    `Manin.hom_ohc_height_transport,
    `Manin.hom_ohc_shift,
    `Manin.hom_ohc_semi,
    `Manin.hom_ohc_boundary,
    `Manin.hom_ohc_diag,
    `Manin.hom_ohc_split_symm,
    `Manin.hom_ohc_height_match,
    `Manin.hom_ohc_abs_inl,
    `Manin.hom_ohc_abs_inr,
    `Manin.hom_ohc_finite_inr,
    `Manin.hom_ohc_abs_two,
    `Manin.hom_ohc_quadric_act,
    `Manin.hom_ohc_vec_cancel,
    `Manin.hom_ohc_line_frame,
    `Manin.hom_ohc_line_line,
    `Manin.hom_ohc_quadric_map,
    `Manin.hom_ohc_le_max,
    `Manin.hom_ohc_entry_le,
    `Manin.hom_ohc_max_pos,
    `Manin.hom_ohc_max_smul,
    `Manin.hom_ohc_matMax_pos,
    `Manin.hom_ohc_abs_neg,
    `Manin.hom_ohc_max_mul_le,
    `Manin.hom_ohc_integral_mul,
    `Manin.hom_ohc_integral_inv,
    `Manin.hom_ohc_max_act,
    `Manin.hom_ohc_matMax_one,
    `Manin.hom_ohc_integral_rational,
    `Manin.hom_ohc_integral_act,
    `Manin.hom_ohc_rational_injective,
    `Manin.hom_ohc_matMax_almost,
    `Manin.hom_ohc_max_almost,
    `Manin.hom_ohc_quadric_boundary_finite,
    `Manin.hom_ohc_quadric_match,
    `Manin.hom_ohc_base_act,
    `Manin.hom_ohc_base_map,
    `Manin.hom_ohc_base_norm,
    `Manin.hom_ohc_quadric_rows,
    `Manin.hom_ohc_quadric_torus,
    `Manin.hom_ohc_quadric_values,
    `Manin.homOhcCompletionField,
    `Manin.homOhcQuadricAction,
    `Manin.homOhcDiagonalScalar,
    `Manin.homOhcDiagonalAction,
    `Manin.homOhcLineScalar,
    `Manin.homOhcLineAction,
    `Manin.homOhcAdelicAction,
    `Manin.HomOhcDiagonal.ext,
    `Manin.HomOhcDiagonal.ext_iff,
    `Manin.HomOhcLine.ext,
    `Manin.HomOhcLine.ext_iff,
    `Manin.homOhcNumberField,
    `Manin.hom_rhd_map_density,
    `Manin.hom_rhd_finite_set,
    `Manin.hom_rhd_prod_smul,
    `Manin.hom_rhd_right_unique,
    `Manin.hom_rhd_quotient_mass,
    `Manin.hom_rhd_mass_unique,
    `Manin.hom_rhd_kernel_mem,
    `Manin.hom_rhd_stabilizer_right,
    `Manin.hom_rhd_measure_lintegral,
    `Manin.hom_rhd_right_invariant,
    `Manin.hom_rhd_metric_range,
    `Manin.hom_rhd_coord_apply,
    `Manin.hom_rhd_coord_map,
    `Manin.hom_rhd_measure_sigma,
    `Manin.hom_rhd_density,
    `Manin.hom_rhd_constant,
    `Manin.hom_rhd_domain_preimage,
    `Manin.hom_rhd_domain_measurable,
    `Manin.hom_rhd_domain,
    `Manin.hom_rhd_restrict,
    `Manin.hom_rhd_subgroup_mul,
    `Manin.hom_rhd_subgroup_inv,
    `Manin.hom_rhd_metric_shift,
    `Manin.hom_rhd_shift,
    `Manin.hom_rhd_kernel_ne,
    `Manin.hom_rhd_haar,
    `Manin.hom_rhd_mass_pos,
    `Manin.hom_rhd_sol_ext,
    `Manin.hom_rhd_y_pt,
    `Manin.hom_rhd_r_pt,
    `Manin.hom_rhd_b_pt,
    `Manin.hom_rhd_y_mul,
    `Manin.hom_rhd_r_mul,
    `Manin.hom_rhd_b_mul,
    `Manin.hom_rhd_y_one,
    `Manin.hom_rhd_r_one,
    `Manin.hom_rhd_b_one,
    `Manin.hom_rhd_y_inv,
    `Manin.hom_rhd_r_inv,
    `Manin.hom_rhd_b_inv,
    `Manin.hom_rhd_y_continuous,
    `Manin.hom_rhd_r_continuous,
    `Manin.hom_rhd_b_continuous,
    `Manin.hom_rhd_pt_continuous,
    `Manin.hom_rhd_sol_noncomm,
    `Manin.hom_rhd_sol_lintegral,
    `Manin.hom_rhd_sol_lintegral_swap,
    `Manin.hom_rhd_scale,
    `Manin.hom_rhd_sol_box,
    `Manin.hom_rhd_sol_box_measurable,
    `Manin.hom_rhd_stab_y,
    `Manin.hom_rhd_stab_measurable,
    `Manin.hom_rhd_ker_r,
    `Manin.hom_rhd_ker_apply,
    `Manin.hom_rhd_stab_lintegral,
    `Manin.hom_rhd_stab_modulus,
    `Manin.hom_rhd_stab_not_left,
    `Manin.hom_rhd_class_eq,
    `Manin.hom_rhd_circle_mem,
    `Manin.hom_rhd_sol_exp,
    `Manin.hom_rhd_sol_range,
    `Manin.hom_rhd_sol_metric,
    `Manin.hom_rhd_exp_measurable,
    `Manin.hom_rhd_sol_fiber,
    `Manin.hom_rhd_sol_density,
    `Manin.hom_rhd_model_mass,
    `Manin.hom_rhd_model_domain,
    `Manin.hom_rhd_model_mass_forced,
    `Manin.hom_rhd_model_exponent,
    `Manin.hom_rhd_model_sign,
    `Manin.hom_rhd_model_sign_full,
    `Manin.hom_rhd_model_order,
    `Manin.hom_rhd_model_unfold,
    `Manin.instT2SpaceHomRhdSol,
    `Manin.instLocallyCompactSpaceHomRhdSol,
    `Manin.instSecondCountableTopologyHomRhdSol,
    `Manin.instIsTopologicalGroupHomRhdSol,
    `Manin.instIsMulLeftInvariantHomRhdSolHomRhdSolHaar,
    `Manin.instBorelSpaceHomRhdSol,
    `Manin.instSigmaFiniteRealHomRhdSolBase,
    `Manin.instSigmaFiniteSubtypeHomRhdSolMemSubgroupHomRhdSolStabKerMultiplicativeRealHomRhdSolLogHomRhdKerHaar,
    `Manin.instCountableSubtypeHomRhdSolMemSubgroupHomRhdSolGamma,
    `Manin.instIsMulRightInvariantHomRhdSolHomRhdSolHaar,
    `Manin.instMeasurableMul₂SubtypeHomRhdSolMemSubgroupHomRhdSolStab,
    `Manin.instIsMulRightInvariantSubtypeHomRhdSolMemSubgroupHomRhdSolStabKerMultiplicativeRealHomRhdSolLogHomRhdKerHaar,
    `Manin.instIsOpenPosMeasureHomRhdSolHomRhdSolHaar,
    `Manin.instIsHaarMeasureHomRhdSolHomRhdSolHaar,
    `Manin.instMeasurableInvSubtypeHomRhdSolMemSubgroupHomRhdSolStab,
    `Manin.instIsFiniteMeasureOnCompactsHomRhdSolHomRhdSolHaar,
    `Manin.instSigmaFiniteHomRhdSolHomRhdSolHaar,
    `Manin.unitary_lattice_h1_killed,
    `Manin.unitary_lattice_h1_finite,
    `Manin.unitary_permutation_h1,
    `Manin.unitary_continuous_cocycle_kernel,
    `Manin.unitary_continuous_cocycle_descend,
    `Manin.unitary_continuous_cocycle_pullback,
    `Manin.unitary_continuous_cocycle_coboundary_iff,
    `Manin.unitaryContinuousOnePullback_bijective,
    `Manin.unitaryContinuousH1Equiv_pullback,
    `Manin.unitary_invariant_cokernel_equiv_apply,
    `Manin.unitary_invariant_cokernel_equiv,
    `Manin.unitary_sign_lattice_h1,
    `Manin.unitary_h2_inflation_eq_zero,
    `Manin.unitary_h2_inflation_eq_zero_iff,
    `Manin.unitary_h2_local_restriction_eq_zero_iff,
    `Manin.hom_lmj_lintegral,
    `Manin.hom_lmj_ratio_pos,
    `Manin.hom_lmj_map,
    `Manin.hom_lmj_log,
    `Manin.hom_lmj_metric,
    `Manin.hom_lmj_det_mul,
    `Manin.hom_lmj_det_one,
    `Manin.hom_lmj_det_ne,
    `Manin.hom_lmj_smooth,
    `Manin.hom_lmj_real,
    `Manin.hom_lmj_abs_unit,
    `Manin.hom_lmj_abs_nonneg,
    `Manin.hom_lmj_abs_pos,
    `Manin.hom_lmj_abs_smul,
    `Manin.hom_lmj_abs_ball,
    `Manin.hom_lmj_abs_mono,
    `Manin.hom_lmj_abs_one_lt,
    `Manin.hom_lmj_abs_le_one,
    `Manin.hom_lmj_abs_measurable,
    `Manin.hom_lmj_abs_real,
    `Manin.hom_lmj_affine,
    `Manin.hom_lmj_plane,
    `Manin.hom_lmj_moebius,
    `Manin.hom_lmj_moebius_deriv,
    `Manin.hom_lmj_det,
    `Manin.hom_lmj_row_one,
    `Manin.hom_lmj_row_mul,
    `Manin.hom_lmj_row_smul,
    `Manin.hom_lmj_row_ne,
    `Manin.hom_lmj_base_ne,
    `Manin.hom_lmj_chart_ne,
    `Manin.hom_lmj_fiber,
    `Manin.hom_lmj_orbit_mul,
    `Manin.hom_lmj_section,
    `Manin.hom_lmj_orbit_surjective,
    `Manin.hom_lmj_entry,
    `Manin.hom_lmj_measurable_group,
    `Manin.hom_lmj_measurable_line,
    `Manin.hom_lmj_measurable_mk,
    `Manin.hom_lmj_row_measurable,
    `Manin.hom_lmj_move_measurable,
    `Manin.hom_lmj_orbit_measurable,
    `Manin.hom_lmj_section_measurable,
    `Manin.hom_lmj_borel_measurable,
    `Manin.hom_lmj_line_measure,
    `Manin.hom_lmj_line_height,
    `Manin.hom_lmj_height_deriv,
    `Manin.hom_lmj_line_metric,
    `Manin.hom_lmj_line_shift,
    `Manin.hom_lmj_line_invariant,
    `Manin.hom_lmj_density_nonconstant,
    `Manin.hom_lmj_character_nontrivial,
    `Manin.hom_lmj_max_norm,
    `Manin.hom_lmj_max_metric,
    `Manin.hom_lmj_test_set,
    `Manin.hom_lmj_density_eq,
    `Manin.hom_lmj_test,
    `Manin.hom_lmj_reversed_sign,
    `Manin.hom_lmj_reversed_inverse,
    `Manin.deepFilter_eq_generators,
    `Manin.deepFilter_isCountablyGenerated,
    `Manin.instMeasurableMul₂SpecialLinearGroupFinOfNatNat_manin,
    `Manin.instMeasurableInvSpecialLinearGroupFinOfNatNatOfMeasurableNeg_manin,
    `Manin.hom_qoh_transitive,
    `Manin.hom_qoh_stabilizer,
    `Manin.hom_qoh_torus_injective,
    `Manin.hom_qoh_stabilizer_torus,
    `Manin.hom_qoh_diag_injective,
    `Manin.homQohAction,
    `Manin.hom_qoh_act,
    `Manin.hom_qoh_equivariant,
    `Manin.hom_qoh_orbit,
    `Manin.hom_qoh_stab,
    `Manin.hom_qoh_stab_adelic,
    `Manin.hom_qoh_full,
    `Manin.hom_qoh_orbits,
    `Manin.hom_qoh_points,
    `Manin.hom_qoh_match,
    `Manin.hom_qoh_package,
    `Manin.hom_qoh_summand,
    `Manin.hom_qoh_coord_invariant,
    `Manin.hom_qoh_weight,
    `Manin.hom_qoh_weight_sum,
    `Manin.hom_qoh_point_act,
    `Manin.hom_qoh_point_test,
    `Manin.homQfcBoundaryBase,
    `Manin.hom_qfc_boundary_character,
    `Manin.hom_qfc_line_character,
    `Manin.hom_qfc_stabilizer_character,
    `Manin.biquadCompletionField,
    `Manin.entropyAttainedLabelFintype,
    `Manin.entropyLeafFinite,
    `Manin.entropyNestedFinite,
    `Manin.homOhcTotalAction,
    `Manin.homOhcTotalScalar,
    `Manin.homRmjAdelicMeasurable,
    `Manin.homRmjCompletionField,
    `Manin.homRmjCompletionProper,
    `Manin.homRmjFiniteProper,
    `Manin.homRmjPlacesCountable,
    `Manin.homRmjQuadricFinite,
    `Manin.homRmjQuadricMeasurable,
    `Manin.homRobCocycles,
    `Manin.hom_rmj_abs_digits,
    `Manin.hom_rmj_abs_finite,
    `Manin.hom_rmj_abs_isometry,
    `Manin.hom_rmj_abs_lt_one,
    `Manin.hom_rmj_abs_number_field,
    `Manin.hom_rmj_act_entry,
    `Manin.hom_rmj_act_measurable,
    `Manin.hom_rmj_act_surjective,
    `Manin.hom_rmj_adelic_exists,
    `Manin.hom_rmj_adelic_metric,
    `Manin.hom_rmj_adelic_ne_zero,
    `Manin.hom_rmj_base_surjective,
    `Manin.hom_rmj_chart_measurable,
    `Manin.hom_rmj_chart_move,
    `Manin.hom_rmj_chart_val,
    `Manin.hom_rmj_density_product,
    `Manin.hom_rmj_diagonal_null,
    `Manin.hom_rmj_entry,
    `Manin.hom_rmj_exists,
    `Manin.hom_rmj_exponent,
    `Manin.hom_rmj_ext,
    `Manin.hom_rmj_frame_norm,
    `Manin.hom_rmj_height_finite,
    `Manin.hom_rmj_integral_measurable,
    `Manin.hom_rmj_integral_ne_zero,
    `Manin.hom_rmj_integral_set,
    `Manin.hom_rmj_line_finite,
    `Manin.hom_rmj_line_measurable,
    `Manin.hom_rmj_max_chart,
    `Manin.hom_rmj_max_measurable,
    `Manin.hom_rmj_max_pos,
    `Manin.hom_rmj_measurable_quadric,
    `Manin.hom_rmj_move_ne,
    `Manin.hom_rmj_move_sub,
    `Manin.hom_rmj_number_field,
    `Manin.hom_rmj_part_measurable,
    `Manin.hom_rmj_pi,
    `Manin.hom_rmj_pi_map,
    `Manin.hom_rmj_piece_box,
    `Manin.hom_rmj_proj_measurable,
    `Manin.hom_rmj_quadric_frames,
    `Manin.hom_rmj_quadric_metric,
    `Manin.hom_rmj_quadric_ne_zero,
    `Manin.hom_rmj_quadric_units,
    `Manin.hom_rmj_restricted,
    `Manin.hom_rmj_scale,
    `Manin.hom_rmj_smul,
    `Manin.hom_rmj_stage_cover,
    `Manin.hom_rmj_stage_measurable,
    `Manin.hom_rmj_test_set,
    `Manin.hom_rmj_two_places,
    `Manin.hom_rmj_unique,
    `Manin.hom_rmj_weights,
    `Manin.hom_cover_integral_eq_sum,
    `Manin.hom_cover_weighted_bound,
    `Manin.hom_cover_weighted_tendsto,
    `Manin.hom_cover_uniform_of_sequential,
    `Manin.hom_cover_period_tendsto_of_sequential,
    `Manin.hom_cover_period_tendsto,
    `Manin.homPeriod_tendsto_of_cover,
    `Manin.homPeriod_tendsto_of_cover_sequential,
    `Manin.unitary_cocycle_local_coboundary_iff,
    `Manin.unitary_finite_cocycle_quotient,
    `Manin.unitary_finite_local_coboundary_iff,
    `Manin.unitary_continuous_local_coboundary_iff,
    `Manin.unitary_boundary_lift_cocycle,
    `Manin.unitary_boundary_connecting_apply,
    `Manin.unitary_boundary_connecting,
    `Manin.unitary_boundary_kernel_equiv,
    `Manin.unitary_boundary_kernel_order,
    `Manin.unitary_continuous_h2_inflation,
    `Manin.unitary_continuous_boundary_connecting,
    `Manin.unitary_continuous_boundary_kernel_order,
    `Manin.unitary_residue_character_trivial,
    `Manin.unitary_residue_localization_ker_le,
    `Manin.unitary_sha_le_compactification,
    `Manin.unitary_cusp_select_primes,
    `Manin.unitary_actual_cusp_select,
    `Manin.unitary_mark_depth_diagonal,
    `Manin.unitary_mark_depth_range,
    `Manin.unitary_mark_depth_antitone,
    `Manin.unitary_mark_preliminary_diagonal,
    `Manin.unitary_mark_initial_depth_of_average,
    `Manin.unitary_mark_initial_diagonal,
    `Manin.unitary_mark_initial_slice_error,
    `Manin.unitary_mark_handoff_diagonal,
    `Manin.unitary_mark_initial_union,
    `Manin.unitary_mark_initial_complement]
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
  let mut missing : Array MessageData := #[]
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
          missing := missing.push m!"Outside dependency plan: {name} ({src}) uses {dep} ({dst})"
  for msg in missing do
    logError msg
  unless missing.isEmpty do
    throwError "Found {missing.size} references outside the dependency plan"
  unless sources == ids.size && sources > 0 do
    throwError "Found {sources} declaration sources for {ids.size} registered proofs and data"
  logInfo m!"Checked {links} direct references among {sources} registered declarations against the dependency plan"
#check Manin.UnitaryListCopy
#print axioms Manin.UnitaryListCopy
#check Manin.unitaryListModulus
#print axioms Manin.unitaryListModulus
#check Manin.unitaryListDelta
#print axioms Manin.unitaryListDelta
#check Manin.UnitaryListAlphabet
#print axioms Manin.UnitaryListAlphabet
#check Manin.unitary_list_last
#print axioms Manin.unitary_list_last
#check Manin.unitary_list_product
#print axioms Manin.unitary_list_product
#check Manin.unitary_list_alphabet
#print axioms Manin.unitary_list_alphabet
#check Manin.unitary_list_entropy
#print axioms Manin.unitary_list_entropy
#check Manin.unitaryResiduePush
#print axioms Manin.unitaryResiduePush
#check Manin.unitaryResidueOmega
#print axioms Manin.unitaryResidueOmega
#check Manin.unitaryResidueMass
#print axioms Manin.unitaryResidueMass
#check Manin.unitaryResidueNu
#print axioms Manin.unitaryResidueNu
#check Manin.UnitaryResidueCutoff
#print axioms Manin.UnitaryResidueCutoff
#check Manin.unitary_residue_cutoff
#print axioms Manin.unitary_residue_cutoff
#check Manin.unitary_residue_density
#print axioms Manin.unitary_residue_density
#check Manin.unitary_residue_last_density
#print axioms Manin.unitary_residue_last_density
#check Manin.unitaryContactProduct
#print axioms Manin.unitaryContactProduct
#check Manin.unitaryContactConvolution
#print axioms Manin.unitaryContactConvolution
#check Manin.unitaryContactProjection
#print axioms Manin.unitaryContactProjection
#check Manin.unitary_contact_coset_average
#print axioms Manin.unitary_contact_coset_average
#check Manin.unitary_contact_convolution_bound
#print axioms Manin.unitary_contact_convolution_bound
#check Manin.unitary_contact_record_bound
#print axioms Manin.unitary_contact_record_bound
#check Manin.unitaryResidueMu
#print axioms Manin.unitaryResidueMu
#check Manin.unitaryResidueSuffixWeight
#print axioms Manin.unitaryResidueSuffixWeight
#check Manin.unitaryResidueMuPlus
#print axioms Manin.unitaryResidueMuPlus
#check Manin.unitary_residue_reverse_chain
#print axioms Manin.unitary_residue_reverse_chain
#check Manin.unitary_residue_zero_fiber
#print axioms Manin.unitary_residue_zero_fiber
#check Manin.unitaryResidueGood
#print axioms Manin.unitaryResidueGood
#check Manin.unitary_residue_domination
#print axioms Manin.unitary_residue_domination
#check Manin.unitary_entropy_card
#print axioms Manin.unitary_entropy_card
#check Manin.unitary_entropy_log_card
#print axioms Manin.unitary_entropy_log_card
#check Manin.unitaryFiniteConvolution
#print axioms Manin.unitaryFiniteConvolution
#check Manin.unitaryCountingL2
#print axioms Manin.unitaryCountingL2
#check Manin.UnitaryDyadicLaw
#print axioms Manin.UnitaryDyadicLaw
#check Manin.UnitaryDyadicPair
#print axioms Manin.UnitaryDyadicPair
#check Manin.UnitaryDyadicTriple
#print axioms Manin.UnitaryDyadicTriple
#check Manin.UnitaryDyadicLaw.convolution
#print axioms Manin.UnitaryDyadicLaw.convolution
#check Manin.unitaryDyadicConvolution
#print axioms Manin.unitaryDyadicConvolution
#check Manin.unitary_contact_convolution_eq_dyadic
#print axioms Manin.unitary_contact_convolution_eq_dyadic
#check Manin.unitary_dyadic_prefix
#print axioms Manin.unitary_dyadic_prefix
#check Manin.unitary_dyadic_remainder
#print axioms Manin.unitary_dyadic_remainder
#check Manin.unitary_dyadic_convolution_at_depth
#print axioms Manin.unitary_dyadic_convolution_at_depth
#check Manin.unitary_dyadic_convolution
#print axioms Manin.unitary_dyadic_convolution
#check Manin.unitary_admissible_contact
#print axioms Manin.unitary_admissible_contact
#check Manin.unitary_coefficient_collision
#print axioms Manin.unitary_coefficient_collision
#check Manin.unitary_coefficient_gap
#print axioms Manin.unitary_coefficient_gap
#check Manin.unitary_norm_hit_card
#print axioms Manin.unitary_norm_hit_card
#check Manin.unitary_norm_hit_zero
#print axioms Manin.unitary_norm_hit_zero
#check Manin.unitary_norm_hit_section
#print axioms Manin.unitary_norm_hit_section
#check Manin.unitary_contact_cutoff_removal
#print axioms Manin.unitary_contact_cutoff_removal
#check Manin.unitary_block_sup_zero
#print axioms Manin.unitary_block_sup_zero
#check Manin.unitary_block_hit_bound
#print axioms Manin.unitary_block_hit_bound
#check Manin.unitary_block_prime_compare
#print axioms Manin.unitary_block_prime_compare
#check Manin.unitary_block_contact_escape
#print axioms Manin.unitary_block_contact_escape
#check Manin.unitary_block_escape
#print axioms Manin.unitary_block_escape
#check Manin.unitary_residue_small_mass
#print axioms Manin.unitary_residue_small_mass
#check Manin.unitary_joint_discard
#print axioms Manin.unitary_joint_discard
#check Manin.unitary_interpolation_monomials
#print axioms Manin.unitary_interpolation_monomials
#check Manin.unitary_interpolation_box
#print axioms Manin.unitary_interpolation_box
#check Manin.unitary_interpolation_lists
#print axioms Manin.unitary_interpolation_lists
#check Manin.unitary_interpolation_degree
#print axioms Manin.unitary_interpolation_degree
#check Manin.unitary_last_tail_comparison
#print axioms Manin.unitary_last_tail_comparison
#check Manin.unitary_last_smooth_comparison
#print axioms Manin.unitary_last_smooth_comparison
#check Manin.unitary_whole_pole_strict
#print axioms Manin.unitary_whole_pole_strict
#check Manin.unitary_whole_pole_slot
#print axioms Manin.unitary_whole_pole_slot
#check Manin.unitary_whole_pole_classes
#print axioms Manin.unitary_whole_pole_classes
#check Manin.unitary_whole_translate_ratio
#print axioms Manin.unitary_whole_translate_ratio
#check Manin.unitary_whole_translate_pair
#print axioms Manin.unitary_whole_translate_pair
#check Manin.unitary_whole_translate_cost
#print axioms Manin.unitary_whole_translate_cost
#check Manin.unitary_whole_translate_off_exception
#print axioms Manin.unitary_whole_translate_off_exception
#check Manin.unitary_whole_translate_exception
#print axioms Manin.unitary_whole_translate_exception
#check Manin.unitary_hecke_type_sum
#print axioms Manin.unitary_hecke_type_sum
#check Manin.unitary_hecke_orbit_norm
#print axioms Manin.unitary_hecke_orbit_norm
#check Manin.unitary_hecke_mixture_norm
#print axioms Manin.unitary_hecke_mixture_norm
#check Manin.unitary_recorded_frame_perturbation
#print axioms Manin.unitary_recorded_frame_perturbation
#check Manin.unitary_recorded_frame_test
#print axioms Manin.unitary_recorded_frame_test
#check Manin.unitary_recorded_frame_error
#print axioms Manin.unitary_recorded_frame_error
#check Manin.unitary_whole_span_unit
#print axioms Manin.unitary_whole_span_unit
#check Manin.unitary_whole_stable_span
#print axioms Manin.unitary_whole_stable_span
#check Manin.unitary_hecke_right_average
#print axioms Manin.unitary_hecke_right_average
#check Manin.unitary_hecke_compression
#print axioms Manin.unitary_hecke_compression
#check Manin.unitary_hecke_exceptional_mass
#print axioms Manin.unitary_hecke_exceptional_mass
#check Manin.unitary_hecke_compression_bound
#print axioms Manin.unitary_hecke_compression_bound
#check Manin.unitary_first_congruence_eq_one
#print axioms Manin.unitary_first_congruence_eq_one
#check Manin.unitary_finite_lattice_action_eq_one
#print axioms Manin.unitary_finite_lattice_action_eq_one
#check Manin.unitary_residue_refinement_ratios
#print axioms Manin.unitary_residue_refinement_ratios
#check Manin.unitary_residue_refinement_failure_iff
#print axioms Manin.unitary_residue_refinement_failure_iff
#check Manin.unitary_residue_refinement_mass
#print axioms Manin.unitary_residue_refinement_mass
#check Manin.unitary_residue_refinement_bound
#print axioms Manin.unitary_residue_refinement_bound
#check Manin.unitary_hecke_type_cauchy
#print axioms Manin.unitary_hecke_type_cauchy
#check Manin.unitary_hecke_slice_bound
#print axioms Manin.unitary_hecke_slice_bound
#check Manin.unitary_hecke_slice_mixture
#print axioms Manin.unitary_hecke_slice_mixture
#check Manin.unitary_whole_adjoint_span_omission
#print axioms Manin.unitary_whole_adjoint_span_omission
#check Manin.unitary_whole_stable_proper_span
#print axioms Manin.unitary_whole_stable_proper_span
#check Manin.unitary_whole_block_irreducible
#print axioms Manin.unitary_whole_block_irreducible
#check Manin.unitary_whole_block_of_steps
#print axioms Manin.unitary_whole_block_of_steps
#check Manin.unitary_hecke_chart_l2
#print axioms Manin.unitary_hecke_chart_l2
#check Manin.unitary_hecke_centered_l2
#print axioms Manin.unitary_hecke_centered_l2
#check Manin.unitary_hecke_evaluation
#print axioms Manin.unitary_hecke_evaluation
#check Manin.unitary_hecke_constant_main_term
#print axioms Manin.unitary_hecke_constant_main_term
#check Manin.unitary_hecke_bump_majorant
#print axioms Manin.unitary_hecke_bump_majorant
#check Manin.unitary_hecke_bump_mass
#print axioms Manin.unitary_hecke_bump_mass
#check Manin.unitary_hecke_enlarged_cusp
#print axioms Manin.unitary_hecke_enlarged_cusp
#check Manin.unitary_hecke_cusp_tail
#print axioms Manin.unitary_hecke_cusp_tail
#check Manin.pgl2_cusp_radius_below_a₁
#print axioms Manin.pgl2_cusp_radius_below_a₁
#check Manin.hom_qnr_exists_unique
#print axioms Manin.hom_qnr_exists_unique
#check Manin.hom_qnr_from_unitary
#print axioms Manin.hom_qnr_from_unitary
#check Manin.hom_qnr_group
#print axioms Manin.hom_qnr_group
#check Manin.hom_qnr_iff
#print axioms Manin.hom_qnr_iff
#check Manin.hom_qnr_limit
#print axioms Manin.hom_qnr_limit
#check Manin.hom_qnr_norm
#print axioms Manin.hom_qnr_norm
#check Manin.hom_qnr_positive
#print axioms Manin.hom_qnr_positive
#check Manin.hom_qnr_rat
#print axioms Manin.hom_qnr_rat
#check Manin.hom_qnr_rat_coefficient
#print axioms Manin.hom_qnr_rat_coefficient
#check Manin.hom_qnr_regularize
#print axioms Manin.hom_qnr_regularize
#check Manin.hom_qnr_residue
#print axioms Manin.hom_qnr_residue
#check Manin.hom_qnr_series
#print axioms Manin.hom_qnr_series
#check Manin.hom_qnr_unitary
#print axioms Manin.hom_qnr_unitary
#check Manin.homQgcModule
#print axioms Manin.homQgcModule
#check Manin.homQgcSmul
#print axioms Manin.homQgcSmul
#check Manin.hom_qgc_affine_square
#print axioms Manin.hom_qgc_affine_square
#check Manin.hom_qgc_apply
#print axioms Manin.hom_qgc_apply
#check Manin.hom_qgc_balance
#print axioms Manin.hom_qgc_balance
#check Manin.hom_qgc_basis
#print axioms Manin.hom_qgc_basis
#check Manin.hom_qgc_change
#print axioms Manin.hom_qgc_change
#check Manin.hom_qgc_chart_square
#print axioms Manin.hom_qgc_chart_square
#check Manin.hom_qgc_comp
#print axioms Manin.hom_qgc_comp
#check Manin.hom_qgc_coord
#print axioms Manin.hom_qgc_coord
#check Manin.hom_qgc_cover
#print axioms Manin.hom_qgc_cover
#check Manin.hom_qgc_den
#print axioms Manin.hom_qgc_den
#check Manin.hom_qgc_diagonal
#print axioms Manin.hom_qgc_diagonal
#check Manin.hom_qgc_duality_add
#print axioms Manin.hom_qgc_duality_add
#check Manin.hom_qgc_duality_mul
#print axioms Manin.hom_qgc_duality_mul
#check Manin.hom_qgc_duality_res
#print axioms Manin.hom_qgc_duality_res
#check Manin.hom_qgc_equation
#print axioms Manin.hom_qgc_equation
#check Manin.hom_qgc_eval_map
#print axioms Manin.hom_qgc_eval_map
#check Manin.hom_qgc_eval_res
#print axioms Manin.hom_qgc_eval_res
#check Manin.hom_qgc_face
#print axioms Manin.hom_qgc_face
#check Manin.hom_qgc_face_ideal
#print axioms Manin.hom_qgc_face_ideal
#check Manin.hom_qgc_face_pair
#print axioms Manin.hom_qgc_face_pair
#check Manin.hom_qgc_face_range
#print axioms Manin.hom_qgc_face_range
#check Manin.hom_qgc_face_triple
#print axioms Manin.hom_qgc_face_triple
#check Manin.hom_qgc_family_apply
#print axioms Manin.hom_qgc_family_apply
#check Manin.hom_qgc_frac
#print axioms Manin.hom_qgc_frac
#check Manin.hom_qgc_global_app
#print axioms Manin.hom_qgc_global_app
#check Manin.hom_qgc_glue
#print axioms Manin.hom_qgc_glue
#check Manin.hom_qgc_id
#print axioms Manin.hom_qgc_id
#check Manin.hom_qgc_iso_local
#print axioms Manin.hom_qgc_iso_local
#check Manin.hom_qgc_jacobian
#print axioms Manin.hom_qgc_jacobian
#check Manin.hom_qgc_lift
#print axioms Manin.hom_qgc_lift
#check Manin.hom_qgc_loc_square
#print axioms Manin.hom_qgc_loc_square
#check Manin.hom_qgc_local_res
#print axioms Manin.hom_qgc_local_res
#check Manin.hom_qgc_mono
#print axioms Manin.hom_qgc_mono
#check Manin.hom_qgc_multiply
#print axioms Manin.hom_qgc_multiply
#check Manin.hom_qgc_multiply_overlap
#print axioms Manin.hom_qgc_multiply_overlap
#check Manin.hom_qgc_multiply_res
#print axioms Manin.hom_qgc_multiply_res
#check Manin.hom_qgc_pair_chart
#print axioms Manin.hom_qgc_pair_chart
#check Manin.hom_qgc_pair_exists
#print axioms Manin.hom_qgc_pair_exists
#check Manin.hom_qgc_pair_res
#print axioms Manin.hom_qgc_pair_res
#check Manin.hom_qgc_pair_value
#print axioms Manin.hom_qgc_pair_value
#check Manin.hom_qgc_product
#print axioms Manin.hom_qgc_product
#check Manin.hom_qgc_regular
#print axioms Manin.hom_qgc_regular
#check Manin.hom_qgc_restrict_square
#print axioms Manin.hom_qgc_restrict_square
#check Manin.hom_qgc_sign
#print axioms Manin.hom_qgc_sign
#check Manin.hom_qgc_smul
#print axioms Manin.hom_qgc_smul
#check Manin.hom_qgc_square
#print axioms Manin.hom_qgc_square
#check Manin.hom_qgc_square_apply
#print axioms Manin.hom_qgc_square_apply
#check Manin.hom_qgc_square_ideal
#print axioms Manin.hom_qgc_square_ideal
#check Manin.hom_qgc_test
#print axioms Manin.hom_qgc_test
#check Manin.hom_qgc_triple_frame
#print axioms Manin.hom_qgc_triple_frame
#check Manin.hom_qgc_triple_open
#print axioms Manin.hom_qgc_triple_open
#check Manin.hom_qgc_triv_app
#print axioms Manin.hom_qgc_triv_app
#check Manin.hom_qgc_union
#print axioms Manin.hom_qgc_union
#check Manin.hom_qgc_value_res
#print axioms Manin.hom_qgc_value_res
#check Manin.homQgpGroup
#print axioms Manin.homQgpGroup
#check Manin.homQgpPairOpen
#print axioms Manin.homQgpPairOpen
#check Manin.homQgpTripleOpen
#print axioms Manin.homQgpTripleOpen
#check Manin.hom_qgp_affine
#print axioms Manin.hom_qgp_affine
#check Manin.hom_qgp_basis
#print axioms Manin.hom_qgp_basis
#check Manin.hom_qgp_bijective
#print axioms Manin.hom_qgp_bijective
#check Manin.hom_qgp_bundle
#print axioms Manin.hom_qgp_bundle
#check Manin.hom_qgp_coeff
#print axioms Manin.hom_qgp_coeff
#check Manin.hom_qgp_comp
#print axioms Manin.hom_qgp_comp
#check Manin.hom_qgp_cover
#print axioms Manin.hom_qgp_cover
#check Manin.hom_qgp_cover_res
#print axioms Manin.hom_qgp_cover_res
#check Manin.hom_qgp_cycle_iff
#print axioms Manin.hom_qgp_cycle_iff
#check Manin.hom_qgp_cycle_mul
#print axioms Manin.hom_qgp_cycle_mul
#check Manin.hom_qgp_degrees
#print axioms Manin.hom_qgp_degrees
#check Manin.hom_qgp_diag
#print axioms Manin.hom_qgp_diag
#check Manin.hom_qgp_diag_coord
#print axioms Manin.hom_qgp_diag_coord
#check Manin.hom_qgp_encode_res
#print axioms Manin.hom_qgp_encode_res
#check Manin.hom_qgp_equiv
#print axioms Manin.hom_qgp_equiv
#check Manin.hom_qgp_eval_res
#print axioms Manin.hom_qgp_eval_res
#check Manin.hom_qgp_gauge
#print axioms Manin.hom_qgp_gauge
#check Manin.hom_qgp_inv
#print axioms Manin.hom_qgp_inv
#check Manin.hom_qgp_left
#print axioms Manin.hom_qgp_left
#check Manin.hom_qgp_matches
#print axioms Manin.hom_qgp_matches
#check Manin.hom_qgp_mul
#print axioms Manin.hom_qgp_mul
#check Manin.hom_qgp_nat
#print axioms Manin.hom_qgp_nat
#check Manin.hom_qgp_off_diagonal
#print axioms Manin.hom_qgp_off_diagonal
#check Manin.hom_qgp_pair
#print axioms Manin.hom_qgp_pair
#check Manin.hom_qgp_pre
#print axioms Manin.hom_qgp_pre
#check Manin.hom_qgp_product_res
#print axioms Manin.hom_qgp_product_res
#check Manin.hom_qgp_pull_res
#print axioms Manin.hom_qgp_pull_res
#check Manin.hom_qgp_range
#print axioms Manin.hom_qgp_range
#check Manin.hom_qgp_rank
#print axioms Manin.hom_qgp_rank
#check Manin.hom_qgp_read
#print axioms Manin.hom_qgp_read
#check Manin.hom_qgp_refl
#print axioms Manin.hom_qgp_refl
#check Manin.hom_qgp_right
#print axioms Manin.hom_qgp_right
#check Manin.hom_qgp_roundtrip
#print axioms Manin.hom_qgp_roundtrip
#check Manin.hom_qgp_row
#print axioms Manin.hom_qgp_row
#check Manin.hom_qgp_section
#print axioms Manin.hom_qgp_section
#check Manin.hom_qgp_sheaf_matches
#print axioms Manin.hom_qgp_sheaf_matches
#check Manin.hom_qgp_tensor
#print axioms Manin.hom_qgp_tensor
#check Manin.hom_qgp_tensor_overlap
#print axioms Manin.hom_qgp_tensor_overlap
#check Manin.hom_qgp_trans
#print axioms Manin.hom_qgp_trans
#check Manin.hom_qgp_transition
#print axioms Manin.hom_qgp_transition
#check Manin.hom_qgp_triple
#print axioms Manin.hom_qgp_triple
#check Manin.hom_qgp_uniq
#print axioms Manin.hom_qgp_uniq
#check Manin.hom_qgp_unique
#print axioms Manin.hom_qgp_unique
#check Manin.hom_qgp_unit
#print axioms Manin.hom_qgp_unit
#check Manin.hom_qgp_unit_res
#print axioms Manin.hom_qgp_unit_res
#check Manin.layerBand_diff_pow
#print axioms Manin.layerBand_diff_pow
#check Manin.layerBand_exp
#print axioms Manin.layerBand_exp
#check Manin.layerBand_exp_diff
#print axioms Manin.layerBand_exp_diff
#check Manin.layerBand_exp_reflect
#print axioms Manin.layerBand_exp_reflect
#check Manin.layerBand_geom
#print axioms Manin.layerBand_geom
#check Manin.layerBand_induction
#print axioms Manin.layerBand_induction
#check Manin.layerBand_inv
#print axioms Manin.layerBand_inv
#check Manin.layerBand_le
#print axioms Manin.layerBand_le
#check Manin.layerBand_mul
#print axioms Manin.layerBand_mul
#check Manin.layerBand_nil
#print axioms Manin.layerBand_nil
#check Manin.layerBand_one
#print axioms Manin.layerBand_one
#check Manin.layerBand_pow
#print axioms Manin.layerBand_pow
#check Manin.layerBand_rat
#print axioms Manin.layerBand_rat
#check Manin.layerBand_std
#print axioms Manin.layerBand_std
#check Manin.layerBand_zero
#print axioms Manin.layerBand_zero
#check Manin.layerLR_apply
#print axioms Manin.layerLR_apply
#check Manin.layerLR_congr
#print axioms Manin.layerLR_congr
#check Manin.layerLR_product
#print axioms Manin.layerLR_product
#check Manin.layerLR_tail
#print axioms Manin.layerLR_tail
#check Manin.layerUM_band
#print axioms Manin.layerUM_band
#check Manin.layerUM_comm
#print axioms Manin.layerUM_comm
#check Manin.layerUM_inj
#print axioms Manin.layerUM_inj
#check Manin.layerUM_mk_eq
#print axioms Manin.layerUM_mk_eq
#check Manin.layerUM_mul
#print axioms Manin.layerUM_mul
#check Manin.layerUM_one
#print axioms Manin.layerUM_one
#check Manin.layerUM_ratio
#print axioms Manin.layerUM_ratio
#check Manin.layerUM_zero
#print axioms Manin.layerUM_zero
#check Manin.layerUTNE_val
#print axioms Manin.layerUTNE_val
#check Manin.layerUTN_aeval
#print axioms Manin.layerUTN_aeval
#check Manin.layerUTN_approx
#print axioms Manin.layerUTN_approx
#check Manin.layerUTN_bch
#print axioms Manin.layerUTN_bch
#check Manin.layerUTN_bracket
#print axioms Manin.layerUTN_bracket
#check Manin.layerUTN_coeff_band
#print axioms Manin.layerUTN_coeff_band
#check Manin.layerUTN_coeff_lie
#print axioms Manin.layerUTN_coeff_lie
#check Manin.layerUTN_coeff_tensor
#print axioms Manin.layerUTN_coeff_tensor
#check Manin.layerUTN_coeff_tmul
#print axioms Manin.layerUTN_coeff_tmul
#check Manin.layerUTN_decomp
#print axioms Manin.layerUTN_decomp
#check Manin.layerUTN_exp_bijective
#print axioms Manin.layerUTN_exp_bijective
#check Manin.layerUTN_exp_log
#print axioms Manin.layerUTN_exp_log
#check Manin.layerUTN_exp_val
#print axioms Manin.layerUTN_exp_val
#check Manin.layerUTN_finite_bch
#print axioms Manin.layerUTN_finite_bch
#check Manin.layerUTN_gle
#print axioms Manin.layerUTN_gle
#check Manin.layerUTN_group_depth
#print axioms Manin.layerUTN_group_depth
#check Manin.layerUTN_group_series
#print axioms Manin.layerUTN_group_series
#check Manin.layerUTN_hU
#print axioms Manin.layerUTN_hU
#check Manin.layerUTN_hb
#print axioms Manin.layerUTN_hb
#check Manin.layerUTN_hh
#print axioms Manin.layerUTN_hh
#check Manin.layerUTN_hi
#print axioms Manin.layerUTN_hi
#check Manin.layerUTN_hpoly
#print axioms Manin.layerUTN_hpoly
#check Manin.layerUTN_integral_iff
#print axioms Manin.layerUTN_integral_iff
#check Manin.layerUTN_integral_line
#print axioms Manin.layerUTN_integral_line
#check Manin.layerUTN_leading
#print axioms Manin.layerUTN_leading
#check Manin.layerUTN_lie_depth
#print axioms Manin.layerUTN_lie_depth
#check Manin.layerUTN_lie_nilpotent
#print axioms Manin.layerUTN_lie_nilpotent
#check Manin.layerUTN_lie_series
#print axioms Manin.layerUTN_lie_series
#check Manin.layerUTN_line_add
#print axioms Manin.layerUTN_line_add
#check Manin.layerUTN_line_pow
#print axioms Manin.layerUTN_line_pow
#check Manin.layerUTN_local_bch
#print axioms Manin.layerUTN_local_bch
#check Manin.layerUTN_local_line
#print axioms Manin.layerUTN_local_line
#check Manin.layerUTN_log_degree
#print axioms Manin.layerUTN_log_degree
#check Manin.layerUTN_log_exp
#print axioms Manin.layerUTN_log_exp
#check Manin.layerUTN_log_inv
#print axioms Manin.layerUTN_log_inv
#check Manin.layerUTN_log_series
#print axioms Manin.layerUTN_log_series
#check Manin.layerUTN_nilpotent
#print axioms Manin.layerUTN_nilpotent
#check Manin.layerUTN_poly_exp
#print axioms Manin.layerUTN_poly_exp
#check Manin.layerUTN_poly_log
#print axioms Manin.layerUTN_poly_log
#check Manin.layerUTN_shallow
#print axioms Manin.layerUTN_shallow
#check Manin.layerUTN_standard
#print axioms Manin.layerUTN_standard
#check Manin.layerUTN_tensor_bijective
#print axioms Manin.layerUTN_tensor_bijective
#check Manin.layerUTN_tensor_line
#print axioms Manin.layerUTN_tensor_line
#check Manin.layerUTN_transfer_series
#print axioms Manin.layerUTN_transfer_series
#check Manin.layerUTN_transvection
#print axioms Manin.layerUTN_transvection
#check Manin.pgl2_cusp_affine_match_mass_le
#print axioms Manin.pgl2_cusp_affine_match_mass_le
#check Manin.pgl2_cusp_affine_matches_card_le_one
#print axioms Manin.pgl2_cusp_affine_matches_card_le_one
#check Manin.pgl2_cusp_affine_matches_empty
#print axioms Manin.pgl2_cusp_affine_matches_empty
#check Manin.homQgcGlobal
#print axioms Manin.homQgcGlobal
#check Manin.homQgpEquiv
#print axioms Manin.homQgpEquiv
#check Manin.homQgpIntrinsicDegree
#print axioms Manin.homQgpIntrinsicDegree
#check Manin.layerUTNChar
#print axioms Manin.layerUTNChar
#check Manin.homQimAdd
#print axioms Manin.homQimAdd
#check Manin.homQimAlg
#print axioms Manin.homQimAlg
#check Manin.homQimAlgSub
#print axioms Manin.homQimAlgSub
#check Manin.homQimMonoid
#print axioms Manin.homQimMonoid
#check Manin.homQimMul
#print axioms Manin.homQimMul
#check Manin.homQimRing
#print axioms Manin.homQimRing
#check Manin.hom_qid_at
#print axioms Manin.hom_qid_at
#check Manin.hom_qid_bijective
#print axioms Manin.hom_qid_bijective
#check Manin.hom_qid_comp
#print axioms Manin.hom_qid_comp
#check Manin.hom_qid_encode_res
#print axioms Manin.hom_qid_encode_res
#check Manin.hom_qid_id
#print axioms Manin.hom_qid_id
#check Manin.hom_qid_local
#print axioms Manin.hom_qid_local
#check Manin.hom_qid_nat
#print axioms Manin.hom_qid_nat
#check Manin.hom_qid_number_field
#print axioms Manin.hom_qid_number_field
#check Manin.hom_qid_place
#print axioms Manin.hom_qid_place
#check Manin.hom_qid_section
#print axioms Manin.hom_qid_section
#check Manin.hom_qid_sigma
#print axioms Manin.hom_qid_sigma
#check Manin.hom_qid_signed
#print axioms Manin.hom_qid_signed
#check Manin.hom_qih_act
#print axioms Manin.hom_qih_act
#check Manin.hom_qih_act_comp
#print axioms Manin.hom_qih_act_comp
#check Manin.hom_qih_act_frame
#print axioms Manin.hom_qih_act_frame
#check Manin.hom_qih_act_one
#print axioms Manin.hom_qih_act_one
#check Manin.hom_qih_act_rows
#print axioms Manin.hom_qih_act_rows
#check Manin.hom_qih_action
#print axioms Manin.hom_qih_action
#check Manin.hom_qih_at
#print axioms Manin.hom_qih_at
#check Manin.hom_qih_baseChange
#print axioms Manin.hom_qih_baseChange
#check Manin.hom_qih_baseChange_independent
#print axioms Manin.hom_qih_baseChange_independent
#check Manin.hom_qih_base_change_chart
#print axioms Manin.hom_qih_base_change_chart
#check Manin.hom_qih_base_div
#print axioms Manin.hom_qih_base_div
#check Manin.hom_qih_base_generator
#print axioms Manin.hom_qih_base_generator
#check Manin.hom_qih_base_jac
#print axioms Manin.hom_qih_base_jac
#check Manin.hom_qih_base_lattice
#print axioms Manin.hom_qih_base_lattice
#check Manin.hom_qih_cartier_act
#print axioms Manin.hom_qih_cartier_act
#check Manin.hom_qih_change
#print axioms Manin.hom_qih_change
#check Manin.hom_qih_equivariant
#print axioms Manin.hom_qih_equivariant
#check Manin.hom_qih_eval_res
#print axioms Manin.hom_qih_eval_res
#check Manin.hom_qih_eval_spec
#print axioms Manin.hom_qih_eval_spec
#check Manin.hom_qih_every_place
#print axioms Manin.hom_qih_every_place
#check Manin.hom_qih_expand
#print axioms Manin.hom_qih_expand
#check Manin.hom_qih_extension_coord
#print axioms Manin.hom_qih_extension_coord
#check Manin.hom_qih_extension_eval
#print axioms Manin.hom_qih_extension_eval
#check Manin.hom_qih_extension_global
#print axioms Manin.hom_qih_extension_global
#check Manin.hom_qih_extension_independent
#print axioms Manin.hom_qih_extension_independent
#check Manin.hom_qih_extension_injective
#print axioms Manin.hom_qih_extension_injective
#check Manin.hom_qih_extension_on
#print axioms Manin.hom_qih_extension_on
#check Manin.hom_qih_extension_section
#print axioms Manin.hom_qih_extension_section
#check Manin.hom_qih_extension_self
#print axioms Manin.hom_qih_extension_self
#check Manin.hom_qih_frame
#print axioms Manin.hom_qih_frame
#check Manin.hom_qih_frame_same
#print axioms Manin.hom_qih_frame_same
#check Manin.hom_qih_generator
#print axioms Manin.hom_qih_generator
#check Manin.hom_qih_generator_value
#print axioms Manin.hom_qih_generator_value
#check Manin.hom_qih_global
#print axioms Manin.hom_qih_global
#check Manin.hom_qih_global_independent
#print axioms Manin.hom_qih_global_independent
#check Manin.hom_qih_global_section
#print axioms Manin.hom_qih_global_section
#check Manin.hom_qih_global_self
#print axioms Manin.hom_qih_global_self
#check Manin.hom_qih_height
#print axioms Manin.hom_qih_height
#check Manin.hom_qih_inf
#print axioms Manin.hom_qih_inf
#check Manin.hom_qih_integral
#print axioms Manin.hom_qih_integral
#check Manin.hom_qih_invariant
#print axioms Manin.hom_qih_invariant
#check Manin.hom_qih_isometry
#print axioms Manin.hom_qih_isometry
#check Manin.hom_qih_jac
#print axioms Manin.hom_qih_jac
#check Manin.hom_qih_jac_ne
#print axioms Manin.hom_qih_jac_ne
#check Manin.hom_qih_lattice
#print axioms Manin.hom_qih_lattice
#check Manin.hom_qih_lift
#print axioms Manin.hom_qih_lift
#check Manin.hom_qih_local
#print axioms Manin.hom_qih_local
#check Manin.hom_qih_local_norm
#print axioms Manin.hom_qih_local_norm
#check Manin.hom_qih_max_chart
#print axioms Manin.hom_qih_max_chart
#check Manin.hom_qih_max_norm
#print axioms Manin.hom_qih_max_norm
#check Manin.hom_qih_metric
#print axioms Manin.hom_qih_metric
#check Manin.hom_qih_model_point
#print axioms Manin.hom_qih_model_point
#check Manin.hom_qih_model_section
#print axioms Manin.hom_qih_model_section
#check Manin.hom_qih_move
#print axioms Manin.hom_qih_move
#check Manin.hom_qih_move_mul
#print axioms Manin.hom_qih_move_mul
#check Manin.hom_qih_move_one
#print axioms Manin.hom_qih_move_one
#check Manin.hom_qih_move_right
#print axioms Manin.hom_qih_move_right
#check Manin.hom_qih_norm
#print axioms Manin.hom_qih_norm
#check Manin.hom_qih_norm_at
#print axioms Manin.hom_qih_norm_at
#check Manin.hom_qih_norm_change
#print axioms Manin.hom_qih_norm_change
#check Manin.hom_qih_number_field
#print axioms Manin.hom_qih_number_field
#check Manin.hom_qih_on
#print axioms Manin.hom_qih_on
#check Manin.hom_qih_pair
#print axioms Manin.hom_qih_pair
#check Manin.hom_qih_place
#print axioms Manin.hom_qih_place
#check Manin.hom_qih_place_metric
#print axioms Manin.hom_qih_place_metric
#check Manin.hom_qih_product
#print axioms Manin.hom_qih_product
#check Manin.hom_qih_pull
#print axioms Manin.hom_qih_pull
#check Manin.hom_qih_pull_change
#print axioms Manin.hom_qih_pull_change
#check Manin.hom_qih_pull_generator
#print axioms Manin.hom_qih_pull_generator
#check Manin.hom_qih_pull_iso
#print axioms Manin.hom_qih_pull_iso
#check Manin.hom_qih_pull_res
#print axioms Manin.hom_qih_pull_res
#check Manin.hom_qih_rescale
#print axioms Manin.hom_qih_rescale
#check Manin.hom_qih_right
#print axioms Manin.hom_qih_right
#check Manin.hom_qih_scaled
#print axioms Manin.hom_qih_scaled
#check Manin.hom_qih_section_independent
#print axioms Manin.hom_qih_section_independent
#check Manin.hom_qih_section_local
#print axioms Manin.hom_qih_section_local
#check Manin.hom_qih_section_res
#print axioms Manin.hom_qih_section_res
#check Manin.hom_qih_section_value
#print axioms Manin.hom_qih_section_value
#check Manin.hom_qih_sigma_global
#print axioms Manin.hom_qih_sigma_global
#check Manin.hom_qih_tensor
#print axioms Manin.hom_qih_tensor
#check Manin.hom_qih_tensor_aux
#print axioms Manin.hom_qih_tensor_aux
#check Manin.hom_qih_translated
#print axioms Manin.hom_qih_translated
#check Manin.hom_qih_twist_map
#print axioms Manin.hom_qih_twist_map
#check Manin.hom_qih_uniform
#print axioms Manin.hom_qih_uniform
#check Manin.hom_qih_universal
#print axioms Manin.hom_qih_universal
#check Manin.hom_qih_up
#print axioms Manin.hom_qih_up
#check Manin.hom_qih_value
#print axioms Manin.hom_qih_value
#check Manin.hom_qih_ι
#print axioms Manin.hom_qih_ι
#check Manin.hom_qim_base_change
#print axioms Manin.hom_qim_base_change
#check Manin.hom_qim_base_den
#print axioms Manin.hom_qim_base_den
#check Manin.hom_qim_base_local
#print axioms Manin.hom_qim_base_local
#check Manin.hom_qim_chart_square
#print axioms Manin.hom_qim_chart_square
#check Manin.hom_qim_clear
#print axioms Manin.hom_qim_clear
#check Manin.hom_qim_comp
#print axioms Manin.hom_qim_comp
#check Manin.hom_qim_cover
#print axioms Manin.hom_qim_cover
#check Manin.hom_qim_cycle
#print axioms Manin.hom_qim_cycle
#check Manin.hom_qim_den
#print axioms Manin.hom_qim_den
#check Manin.hom_qim_eval_resLE
#print axioms Manin.hom_qim_eval_resLE
#check Manin.hom_qim_face
#print axioms Manin.hom_qim_face
#check Manin.hom_qim_finite
#print axioms Manin.hom_qim_finite
#check Manin.hom_qim_finite_type
#print axioms Manin.hom_qim_finite_type
#check Manin.hom_qim_generic
#print axioms Manin.hom_qim_generic
#check Manin.hom_qim_generic_chart
#print axioms Manin.hom_qim_generic_chart
#check Manin.hom_qim_generic_compat
#print axioms Manin.hom_qim_generic_compat
#check Manin.hom_qim_generic_exists
#print axioms Manin.hom_qim_generic_exists
#check Manin.hom_qim_generic_fst
#print axioms Manin.hom_qim_generic_fst
#check Manin.hom_qim_generic_intersection
#print axioms Manin.hom_qim_generic_intersection
#check Manin.hom_qim_generic_open
#print axioms Manin.hom_qim_generic_open
#check Manin.hom_qim_generic_over
#print axioms Manin.hom_qim_generic_over
#check Manin.hom_qim_generic_pair
#print axioms Manin.hom_qim_generic_pair
#check Manin.hom_qim_generic_snd
#print axioms Manin.hom_qim_generic_snd
#check Manin.hom_qim_generic_value
#print axioms Manin.hom_qim_generic_value
#check Manin.hom_qim_global_square
#print axioms Manin.hom_qim_global_square
#check Manin.hom_qim_glue_face
#print axioms Manin.hom_qim_glue_face
#check Manin.hom_qim_id
#print axioms Manin.hom_qim_id
#check Manin.hom_qim_in_over
#print axioms Manin.hom_qim_in_over
#check Manin.hom_qim_include
#print axioms Manin.hom_qim_include
#check Manin.hom_qim_induction
#print axioms Manin.hom_qim_induction
#check Manin.hom_qim_integral
#print axioms Manin.hom_qim_integral
#check Manin.hom_qim_jac
#print axioms Manin.hom_qim_jac
#check Manin.hom_qim_jac_val
#print axioms Manin.hom_qim_jac_val
#check Manin.hom_qim_jacobian
#print axioms Manin.hom_qim_jacobian
#check Manin.hom_qim_le
#print axioms Manin.hom_qim_le
#check Manin.hom_qim_lift
#print axioms Manin.hom_qim_lift
#check Manin.hom_qim_localization
#print axioms Manin.hom_qim_localization
#check Manin.hom_qim_of_clear
#print axioms Manin.hom_qim_of_clear
#check Manin.hom_qim_on_den
#print axioms Manin.hom_qim_on_den
#check Manin.hom_qim_open
#print axioms Manin.hom_qim_open
#check Manin.hom_qim_open_of_loc
#print axioms Manin.hom_qim_open_of_loc
#check Manin.hom_qim_pair_den
#print axioms Manin.hom_qim_pair_den
#check Manin.hom_qim_pair_eq
#print axioms Manin.hom_qim_pair_eq
#check Manin.hom_qim_pair_pullback
#print axioms Manin.hom_qim_pair_pullback
#check Manin.hom_qim_pair_range
#print axioms Manin.hom_qim_pair_range
#check Manin.hom_qim_pair_value
#print axioms Manin.hom_qim_pair_value
#check Manin.hom_qim_preimage
#print axioms Manin.hom_qim_preimage
#check Manin.hom_qim_proj_pair
#print axioms Manin.hom_qim_proj_pair
#check Manin.hom_qim_pull_range
#print axioms Manin.hom_qim_pull_range
#check Manin.hom_qim_pullback
#print axioms Manin.hom_qim_pullback
#check Manin.hom_qim_res_base
#print axioms Manin.hom_qim_res_base
#check Manin.hom_qim_rotate_le
#print axioms Manin.hom_qim_rotate_le
#check Manin.hom_qim_scalar
#print axioms Manin.hom_qim_scalar
#check Manin.hom_qim_self
#print axioms Manin.hom_qim_self
#check Manin.hom_qim_sign_map
#print axioms Manin.hom_qim_sign_map
#check Manin.hom_qim_specialize
#print axioms Manin.hom_qim_specialize
#check Manin.hom_qim_third
#print axioms Manin.hom_qim_third
#check Manin.hom_qim_transfer
#print axioms Manin.hom_qim_transfer
#check Manin.hom_qim_value_res
#print axioms Manin.hom_qim_value_res
#check Manin.hom_qip_cancel
#print axioms Manin.hom_qip_cancel
#check Manin.hom_qip_den
#print axioms Manin.hom_qip_den
#check Manin.hom_qip_emb
#print axioms Manin.hom_qip_emb
#check Manin.hom_qip_eval
#print axioms Manin.hom_qip_eval
#check Manin.hom_qip_exists
#print axioms Manin.hom_qip_exists
#check Manin.hom_qip_ext
#print axioms Manin.hom_qip_ext
#check Manin.hom_qip_fraction
#print axioms Manin.hom_qip_fraction
#check Manin.hom_qip_integral
#print axioms Manin.hom_qip_integral
#check Manin.hom_qip_lift
#print axioms Manin.hom_qip_lift
#check Manin.hom_qip_max
#print axioms Manin.hom_qip_max
#check Manin.hom_qip_max_iff
#print axioms Manin.hom_qip_max_iff
#check Manin.hom_qip_mem
#print axioms Manin.hom_qip_mem
#check Manin.hom_qip_mem_iff
#print axioms Manin.hom_qip_mem_iff
#check Manin.hom_qip_moves
#print axioms Manin.hom_qip_moves
#check Manin.hom_qip_moves_unique
#print axioms Manin.hom_qip_moves_unique
#check Manin.hom_qip_ratio
#print axioms Manin.hom_qip_ratio
#check Manin.hom_qip_rescale
#print axioms Manin.hom_qip_rescale
#check Manin.hom_qip_right
#print axioms Manin.hom_qip_right
#check Manin.hom_qip_right_exists
#print axioms Manin.hom_qip_right_exists
#check Manin.hom_qip_right_mul
#print axioms Manin.hom_qip_right_mul
#check Manin.hom_qip_right_one
#print axioms Manin.hom_qip_right_one
#check Manin.hom_qip_row
#print axioms Manin.hom_qip_row
#check Manin.hom_qip_scale
#print axioms Manin.hom_qip_scale
#check Manin.hom_qip_target
#print axioms Manin.hom_qip_target
#check Manin.hom_qip_u
#print axioms Manin.hom_qip_u
#check Manin.hom_qip_v
#print axioms Manin.hom_qip_v
#check Manin.hom_qiu_apply_inv
#print axioms Manin.hom_qiu_apply_inv
#check Manin.hom_qiu_inverse
#print axioms Manin.hom_qiu_inverse
#check Manin.hom_qiu_universal
#print axioms Manin.hom_qiu_universal
#check Manin.hom_qap_add
#print axioms Manin.hom_qap_add
#check Manin.hom_qap_affine
#print axioms Manin.hom_qap_affine
#check Manin.hom_qap_bij
#print axioms Manin.hom_qap_bij
#check Manin.hom_qap_bij_on
#print axioms Manin.hom_qap_bij_on
#check Manin.hom_qap_chart
#print axioms Manin.hom_qap_chart
#check Manin.hom_qap_chart_domain
#print axioms Manin.hom_qap_chart_domain
#check Manin.hom_qap_clear
#print axioms Manin.hom_qap_clear
#check Manin.hom_qap_clear_covec
#print axioms Manin.hom_qap_clear_covec
#check Manin.hom_qap_clear_vec
#print axioms Manin.hom_qap_clear_vec
#check Manin.hom_qap_cover
#print axioms Manin.hom_qap_cover
#check Manin.hom_qap_data
#print axioms Manin.hom_qap_data
#check Manin.hom_qap_eval
#print axioms Manin.hom_qap_eval
#check Manin.hom_qap_extend
#print axioms Manin.hom_qap_extend
#check Manin.hom_qap_extend_coeff
#print axioms Manin.hom_qap_extend_coeff
#check Manin.hom_qap_finite
#print axioms Manin.hom_qap_finite
#check Manin.hom_qap_glue
#print axioms Manin.hom_qap_glue
#check Manin.hom_qap_glue_ring
#print axioms Manin.hom_qap_glue_ring
#check Manin.hom_qap_inf
#print axioms Manin.hom_qap_inf
#check Manin.hom_qap_inj
#print axioms Manin.hom_qap_inj
#check Manin.hom_qap_local_inj
#print axioms Manin.hom_qap_local_inj
#check Manin.hom_qap_minj
#print axioms Manin.hom_qap_minj
#check Manin.hom_qap_move
#print axioms Manin.hom_qap_move
#check Manin.hom_qap_pair
#print axioms Manin.hom_qap_pair
#check Manin.hom_qap_partition
#print axioms Manin.hom_qap_partition
#check Manin.hom_qap_projective
#print axioms Manin.hom_qap_projective
#check Manin.hom_qap_rank
#print axioms Manin.hom_qap_rank
#check Manin.hom_qap_reconstruct
#print axioms Manin.hom_qap_reconstruct
#check Manin.hom_qap_restrict
#print axioms Manin.hom_qap_restrict
#check Manin.hom_qap_sections
#print axioms Manin.hom_qap_sections
#check Manin.hom_qap_smul
#print axioms Manin.hom_qap_smul
#check Manin.hom_qap_split
#print axioms Manin.hom_qap_split
#check Manin.hom_qap_sub
#print axioms Manin.hom_qap_sub
#check Manin.hom_qap_swap
#print axioms Manin.hom_qap_swap
#check Manin.hom_qap_tensor
#print axioms Manin.hom_qap_tensor
#check Manin.hom_qap_unit
#print axioms Manin.hom_qap_unit
#check Manin.hom_qar_loc
#print axioms Manin.hom_qar_loc
#check Manin.hom_qar_on
#print axioms Manin.hom_qar_on
#check Manin.hom_qar_regular
#print axioms Manin.hom_qar_regular
#check Manin.hom_qar_scalar
#print axioms Manin.hom_qar_scalar
#check Manin.hom_qat_basis
#print axioms Manin.hom_qat_basis
#check Manin.hom_qat_bundle
#print axioms Manin.hom_qat_bundle
#check Manin.hom_qat_class
#print axioms Manin.hom_qat_class
#check Manin.hom_qat_cover
#print axioms Manin.hom_qat_cover
#check Manin.hom_qat_degree
#print axioms Manin.hom_qat_degree
#check Manin.hom_qat_degrees
#print axioms Manin.hom_qat_degrees
#check Manin.hom_qat_eval
#print axioms Manin.hom_qat_eval
#check Manin.hom_qat_exists
#print axioms Manin.hom_qat_exists
#check Manin.hom_qat_ext
#print axioms Manin.hom_qat_ext
#check Manin.hom_qat_glue
#print axioms Manin.hom_qat_glue
#check Manin.hom_qat_inverse
#print axioms Manin.hom_qat_inverse
#check Manin.hom_qat_inverse_tensor
#print axioms Manin.hom_qat_inverse_tensor
#check Manin.hom_qat_line_rank
#print axioms Manin.hom_qat_line_rank
#check Manin.hom_qat_mul
#print axioms Manin.hom_qat_mul
#check Manin.hom_qat_one
#print axioms Manin.hom_qat_one
#check Manin.hom_qat_pair_res
#print axioms Manin.hom_qat_pair_res
#check Manin.hom_qat_rank_iso
#print axioms Manin.hom_qat_rank_iso
#check Manin.hom_qat_rank_one
#print axioms Manin.hom_qat_rank_one
#check Manin.hom_qat_tensor
#print axioms Manin.hom_qat_tensor
#check Manin.hom_qat_unique
#print axioms Manin.hom_qat_unique
#check Manin.hom_qat_universal
#print axioms Manin.hom_qat_universal
#check Manin.hom_qat_value
#print axioms Manin.hom_qat_value
#check Manin.hom_qat_zero
#print axioms Manin.hom_qat_zero
#check Manin.layerUTN_all_sizes
#print axioms Manin.layerUTN_all_sizes
#check Manin.layerUTN_apply
#print axioms Manin.layerUTN_apply
#check Manin.layerUTN_coeff_elementary
#print axioms Manin.layerUTN_coeff_elementary
#check Manin.layerUTN_cofinite
#print axioms Manin.layerUTN_cofinite
#check Manin.layerUTN_cofinite_entry
#print axioms Manin.layerUTN_cofinite_entry
#check Manin.layerUTN_direction
#print axioms Manin.layerUTN_direction
#check Manin.layerUTN_entry_add
#print axioms Manin.layerUTN_entry_add
#check Manin.layerUTN_entry_bracket
#print axioms Manin.layerUTN_entry_bracket
#check Manin.layerUTN_entry_contraction
#print axioms Manin.layerUTN_entry_contraction
#check Manin.layerUTN_entry_detects
#print axioms Manin.layerUTN_entry_detects
#check Manin.layerUTN_entry_function
#print axioms Manin.layerUTN_entry_function
#check Manin.layerUTN_entry_layer
#print axioms Manin.layerUTN_entry_layer
#check Manin.layerUTN_entry_line
#print axioms Manin.layerUTN_entry_line
#check Manin.layerUTN_entry_line_mem
#print axioms Manin.layerUTN_entry_line_mem
#check Manin.layerUTN_entry_nonzero
#print axioms Manin.layerUTN_entry_nonzero
#check Manin.layerUTN_entry_range
#print axioms Manin.layerUTN_entry_range
#check Manin.layerUTN_entry_witness
#print axioms Manin.layerUTN_entry_witness
#check Manin.layerUTN_entry_zero
#print axioms Manin.layerUTN_entry_zero
#check Manin.layerUTN_local_defect
#print axioms Manin.layerUTN_local_defect
#check Manin.layerUTN_local_entry
#print axioms Manin.layerUTN_local_entry
#check Manin.layerUTN_local_onto
#print axioms Manin.layerUTN_local_onto
#check Manin.layerUTN_log_defect
#print axioms Manin.layerUTN_log_defect
#check Manin.layerUTN_log_leading
#print axioms Manin.layerUTN_log_leading
#check Manin.layerUTN_log_onto
#print axioms Manin.layerUTN_log_onto
#check Manin.homQihMetric
#print axioms Manin.homQihMetric
#check Manin.homQimGlue
#print axioms Manin.homQimGlue
#check Manin.homQidSigma
#print axioms Manin.homQidSigma
#check Manin.homQatDegree
#print axioms Manin.homQatDegree
#check Manin.homQicAlg
#print axioms Manin.homQicAlg
#check Manin.homQicModule
#print axioms Manin.homQicModule
#check Manin.homQicSmul
#print axioms Manin.homQicSmul
#check Manin.hom_qic_act
#print axioms Manin.hom_qic_act
#check Manin.hom_qic_affine
#print axioms Manin.hom_qic_affine
#check Manin.hom_qic_anti_coord
#print axioms Manin.hom_qic_anti_coord
#check Manin.hom_qic_anti_matches
#print axioms Manin.hom_qic_anti_matches
#check Manin.hom_qic_at
#print axioms Manin.hom_qic_at
#check Manin.hom_qic_baseChange
#print axioms Manin.hom_qic_baseChange
#check Manin.hom_qic_basis
#print axioms Manin.hom_qic_basis
#check Manin.hom_qic_coord
#print axioms Manin.hom_qic_coord
#check Manin.hom_qic_coord_iff
#print axioms Manin.hom_qic_coord_iff
#check Manin.hom_qic_cover
#print axioms Manin.hom_qic_cover
#check Manin.hom_qic_d_add
#print axioms Manin.hom_qic_d_add
#check Manin.hom_qic_d_const
#print axioms Manin.hom_qic_d_const
#check Manin.hom_qic_d_mul
#print axioms Manin.hom_qic_d_mul
#check Manin.hom_qic_d_res
#print axioms Manin.hom_qic_d_res
#check Manin.hom_qic_descent
#print axioms Manin.hom_qic_descent
#check Manin.hom_qic_det_coord
#print axioms Manin.hom_qic_det_coord
#check Manin.hom_qic_diff_res
#print axioms Manin.hom_qic_diff_res
#check Manin.hom_qic_dual_change
#print axioms Manin.hom_qic_dual_change
#check Manin.hom_qic_dual_iff
#print axioms Manin.hom_qic_dual_iff
#check Manin.hom_qic_etale
#print axioms Manin.hom_qic_etale
#check Manin.hom_qic_exists
#print axioms Manin.hom_qic_exists
#check Manin.hom_qic_extend
#print axioms Manin.hom_qic_extend
#check Manin.hom_qic_extension
#print axioms Manin.hom_qic_extension
#check Manin.hom_qic_frame
#print axioms Manin.hom_qic_frame
#check Manin.hom_qic_frame_res
#print axioms Manin.hom_qic_frame_res
#check Manin.hom_qic_glue
#print axioms Manin.hom_qic_glue
#check Manin.hom_qic_jac
#print axioms Manin.hom_qic_jac
#check Manin.hom_qic_linear
#print axioms Manin.hom_qic_linear
#check Manin.hom_qic_matches
#print axioms Manin.hom_qic_matches
#check Manin.hom_qic_mobius
#print axioms Manin.hom_qic_mobius
#check Manin.hom_qic_mul_one
#print axioms Manin.hom_qic_mul_one
#check Manin.hom_qic_multiplier
#print axioms Manin.hom_qic_multiplier
#check Manin.hom_qic_nat
#print axioms Manin.hom_qic_nat
#check Manin.hom_qic_omega_matches
#print axioms Manin.hom_qic_omega_matches
#check Manin.hom_qic_on_chart
#print axioms Manin.hom_qic_on_chart
#check Manin.hom_qic_open
#print axioms Manin.hom_qic_open
#check Manin.hom_qic_res_smul
#print axioms Manin.hom_qic_res_smul
#check Manin.hom_qic_slope_value
#print axioms Manin.hom_qic_slope_value
#check Manin.hom_qic_smul
#print axioms Manin.hom_qic_smul
#check Manin.hom_qic_tensor
#print axioms Manin.hom_qic_tensor
#check Manin.hom_qic_test
#print axioms Manin.hom_qic_test
#check Manin.hom_qic_top_change
#print axioms Manin.hom_qic_top_change
#check Manin.hom_qic_unique
#print axioms Manin.hom_qic_unique
#check Manin.hom_qic_universal
#print axioms Manin.hom_qic_universal
#check Manin.hom_qic_wedge_action
#print axioms Manin.hom_qic_wedge_action
#check Manin.homQdiModule
#print axioms Manin.homQdiModule
#check Manin.homQdiSmul
#print axioms Manin.homQdiSmul
#check Manin.hom_qdi_action
#print axioms Manin.hom_qdi_action
#check Manin.hom_qdi_affine
#print axioms Manin.hom_qdi_affine
#check Manin.hom_qdi_at
#print axioms Manin.hom_qdi_at
#check Manin.hom_qdi_base_den
#print axioms Manin.hom_qdi_base_den
#check Manin.hom_qdi_base_eq
#print axioms Manin.hom_qdi_base_eq
#check Manin.hom_qdi_base_kernel
#print axioms Manin.hom_qdi_base_kernel
#check Manin.hom_qdi_basis_coord
#print axioms Manin.hom_qdi_basis_coord
#check Manin.hom_qdi_basis_res
#print axioms Manin.hom_qdi_basis_res
#check Manin.hom_qdi_chart
#print axioms Manin.hom_qdi_chart
#check Manin.hom_qdi_chart_action
#print axioms Manin.hom_qdi_chart_action
#check Manin.hom_qdi_chart_value
#print axioms Manin.hom_qdi_chart_value
#check Manin.hom_qdi_closed
#print axioms Manin.hom_qdi_closed
#check Manin.hom_qdi_coord
#print axioms Manin.hom_qdi_coord
#check Manin.hom_qdi_coord_res
#print axioms Manin.hom_qdi_coord_res
#check Manin.hom_qdi_det
#print axioms Manin.hom_qdi_det
#check Manin.hom_qdi_det_eval
#print axioms Manin.hom_qdi_det_eval
#check Manin.hom_qdi_eval
#print axioms Manin.hom_qdi_eval
#check Manin.hom_qdi_ext
#print axioms Manin.hom_qdi_ext
#check Manin.hom_qdi_extend
#print axioms Manin.hom_qdi_extend
#check Manin.hom_qdi_fun_glue
#print axioms Manin.hom_qdi_fun_glue
#check Manin.hom_qdi_gen_res
#print axioms Manin.hom_qdi_gen_res
#check Manin.hom_qdi_invariant
#print axioms Manin.hom_qdi_invariant
#check Manin.hom_qdi_inverse
#print axioms Manin.hom_qdi_inverse
#check Manin.hom_qdi_kernel
#print axioms Manin.hom_qdi_kernel
#check Manin.hom_qdi_le
#print axioms Manin.hom_qdi_le
#check Manin.hom_qdi_matches
#print axioms Manin.hom_qdi_matches
#check Manin.hom_qdi_mem
#print axioms Manin.hom_qdi_mem
#check Manin.hom_qdi_ne
#print axioms Manin.hom_qdi_ne
#check Manin.hom_qdi_normalize
#print axioms Manin.hom_qdi_normalize
#check Manin.hom_qdi_one
#print axioms Manin.hom_qdi_one
#check Manin.hom_qdi_power_matches
#print axioms Manin.hom_qdi_power_matches
#check Manin.hom_qdi_principal
#print axioms Manin.hom_qdi_principal
#check Manin.hom_qdi_product_section
#print axioms Manin.hom_qdi_product_section
#check Manin.hom_qdi_pull
#print axioms Manin.hom_qdi_pull
#check Manin.hom_qdi_regular
#print axioms Manin.hom_qdi_regular
#check Manin.hom_qdi_res
#print axioms Manin.hom_qdi_res
#check Manin.hom_qdi_restrict
#print axioms Manin.hom_qdi_restrict
#check Manin.hom_qdi_scalar
#print axioms Manin.hom_qdi_scalar
#check Manin.hom_qdi_section
#print axioms Manin.hom_qdi_section
#check Manin.hom_qdi_section_coord
#print axioms Manin.hom_qdi_section_coord
#check Manin.hom_qdi_smul
#print axioms Manin.hom_qdi_smul
#check Manin.hom_qdi_tensor
#print axioms Manin.hom_qdi_tensor
#check Manin.hom_qdi_universal
#print axioms Manin.hom_qdi_universal
#check Manin.hom_qdi_value
#print axioms Manin.hom_qdi_value
#check Manin.hom_qdi_variables
#print axioms Manin.hom_qdi_variables
#check Manin.hom_qod_class
#print axioms Manin.hom_qod_class
#check Manin.hom_qod_data
#print axioms Manin.hom_qod_data
#check Manin.hom_qod_degree
#print axioms Manin.hom_qod_degree
#check Manin.hom_qod_equation
#print axioms Manin.hom_qod_equation
#check Manin.hom_qof_frames
#print axioms Manin.hom_qof_frames
#check Manin.hom_qon_complement
#print axioms Manin.hom_qon_complement
#check Manin.hom_qon_diagonal
#print axioms Manin.hom_qon_diagonal
#check Manin.hom_qon_integral
#print axioms Manin.hom_qon_integral
#check Manin.hom_qon_irreducible
#print axioms Manin.hom_qon_irreducible
#check Manin.hom_qon_line
#print axioms Manin.hom_qon_line
#check Manin.hom_qon_local
#print axioms Manin.hom_qon_local
#check Manin.hom_qon_open
#print axioms Manin.hom_qon_open
#check Manin.hom_qon_poly
#print axioms Manin.hom_qon_poly
#check Manin.hom_qon_range
#print axioms Manin.hom_qon_range
#check Manin.hom_qon_source
#print axioms Manin.hom_qon_source
#check Manin.hom_qon_stalk
#print axioms Manin.hom_qon_stalk
#check Manin.hom_qop_affine
#print axioms Manin.hom_qop_affine
#check Manin.hom_qop_basic
#print axioms Manin.hom_qop_basic
#check Manin.hom_qop_basis
#print axioms Manin.hom_qop_basis
#check Manin.hom_qop_boundary
#print axioms Manin.hom_qop_boundary
#check Manin.hom_qop_character
#print axioms Manin.hom_qop_character
#check Manin.hom_qop_chart
#print axioms Manin.hom_qop_chart
#check Manin.hom_qop_degree
#print axioms Manin.hom_qop_degree
#check Manin.hom_qop_eq
#print axioms Manin.hom_qop_eq
#check Manin.hom_qop_equal
#print axioms Manin.hom_qop_equal
#check Manin.hom_qop_exact
#print axioms Manin.hom_qop_exact
#check Manin.hom_qop_f
#print axioms Manin.hom_qop_f
#check Manin.hom_qop_faces
#print axioms Manin.hom_qop_faces
#check Manin.hom_qop_gauge
#print axioms Manin.hom_qop_gauge
#check Manin.hom_qop_global
#print axioms Manin.hom_qop_global
#check Manin.hom_qop_i
#print axioms Manin.hom_qop_i
#check Manin.hom_qop_image
#print axioms Manin.hom_qop_image
#check Manin.hom_qop_inj
#print axioms Manin.hom_qop_inj
#check Manin.hom_qop_j
#print axioms Manin.hom_qop_j
#check Manin.hom_qop_kernel
#print axioms Manin.hom_qop_kernel
#check Manin.hom_qop_left
#print axioms Manin.hom_qop_left
#check Manin.hom_qop_lift
#print axioms Manin.hom_qop_lift
#check Manin.hom_qop_nat
#print axioms Manin.hom_qop_nat
#check Manin.hom_qop_pair
#print axioms Manin.hom_qop_pair
#check Manin.hom_qop_raw
#print axioms Manin.hom_qop_raw
#check Manin.hom_qop_restrict
#print axioms Manin.hom_qop_restrict
#check Manin.hom_qop_right
#print axioms Manin.hom_qop_right
#check Manin.hom_qop_row
#print axioms Manin.hom_qop_row
#check Manin.hom_qop_small
#print axioms Manin.hom_qop_small
#check Manin.hom_qop_step
#print axioms Manin.hom_qop_step
#check Manin.hom_qop_sub
#print axioms Manin.hom_qop_sub
#check Manin.hom_qop_surjective
#print axioms Manin.hom_qop_surjective
#check Manin.hom_qop_unit
#print axioms Manin.hom_qop_unit
#check Manin.hom_qoq_basis
#print axioms Manin.hom_qoq_basis
#check Manin.hom_qoq_char_ker
#print axioms Manin.hom_qoq_char_ker
#check Manin.hom_qoq_degree
#print axioms Manin.hom_qoq_degree
#check Manin.hom_qoq_diagonal
#print axioms Manin.hom_qoq_diagonal
#check Manin.hom_qoq_exists
#print axioms Manin.hom_qoq_exists
#check Manin.hom_qoq_kernel
#print axioms Manin.hom_qoq_kernel
#check Manin.hom_qoq_kernel_group
#print axioms Manin.hom_qoq_kernel_group
#check Manin.hom_qoq_mul
#print axioms Manin.hom_qoq_mul
#check Manin.hom_qoq_present
#print axioms Manin.hom_qoq_present
#check Manin.hom_qoq_product
#print axioms Manin.hom_qoq_product
#check Manin.hom_qoq_res
#print axioms Manin.hom_qoq_res
#check Manin.hom_qoq_row
#print axioms Manin.hom_qoq_row
#check Manin.hom_qoq_value
#print axioms Manin.hom_qoq_value
#check Manin.hom_qor_double
#print axioms Manin.hom_qor_double
#check Manin.hom_qor_equiv
#print axioms Manin.hom_qor_equiv
#check Manin.hom_qor_gauge
#print axioms Manin.hom_qor_gauge
#check Manin.hom_qor_image
#print axioms Manin.hom_qor_image
#check Manin.hom_qor_inf
#print axioms Manin.hom_qor_inf
#check Manin.hom_qor_le
#print axioms Manin.hom_qor_le
#check Manin.hom_qor_lift
#print axioms Manin.hom_qor_lift
#check Manin.hom_qor_matches
#print axioms Manin.hom_qor_matches
#check Manin.hom_qor_open
#print axioms Manin.hom_qor_open
#check Manin.hom_qor_pic_iff
#print axioms Manin.hom_qor_pic_iff
#check Manin.hom_qor_pre
#print axioms Manin.hom_qor_pre
#check Manin.hom_qor_rank
#print axioms Manin.hom_qor_rank
#check Manin.hom_qor_read
#print axioms Manin.hom_qor_read
#check Manin.hom_qor_tensor
#print axioms Manin.hom_qor_tensor
#check Manin.hom_qor_transport
#print axioms Manin.hom_qor_transport
#check Manin.hom_qor_unique
#print axioms Manin.hom_qor_unique
#check Manin.hom_qor_unit
#print axioms Manin.hom_qor_unit
#check Manin.hom_qah_abs
#print axioms Manin.hom_qah_abs
#check Manin.hom_qah_action
#print axioms Manin.hom_qah_action
#check Manin.hom_qah_action_cover
#print axioms Manin.hom_qah_action_cover
#check Manin.hom_qah_any
#print axioms Manin.hom_qah_any
#check Manin.hom_qah_at
#print axioms Manin.hom_qah_at
#check Manin.hom_qah_base_iso
#print axioms Manin.hom_qah_base_iso
#check Manin.hom_qah_base_sigma
#print axioms Manin.hom_qah_base_sigma
#check Manin.hom_qah_base_value
#print axioms Manin.hom_qah_base_value
#check Manin.hom_qah_cartier
#print axioms Manin.hom_qah_cartier
#check Manin.hom_qah_chart
#print axioms Manin.hom_qah_chart
#check Manin.hom_qah_cocycle
#print axioms Manin.hom_qah_cocycle
#check Manin.hom_qah_comp
#print axioms Manin.hom_qah_comp
#check Manin.hom_qah_continuous
#print axioms Manin.hom_qah_continuous
#check Manin.hom_qah_continuous_height
#print axioms Manin.hom_qah_continuous_height
#check Manin.hom_qah_cover
#print axioms Manin.hom_qah_cover
#check Manin.hom_qah_den
#print axioms Manin.hom_qah_den
#check Manin.hom_qah_diagonal
#print axioms Manin.hom_qah_diagonal
#check Manin.hom_qah_equivariant
#print axioms Manin.hom_qah_equivariant
#check Manin.hom_qah_every_place
#print axioms Manin.hom_qah_every_place
#check Manin.hom_qah_extend
#print axioms Manin.hom_qah_extend
#check Manin.hom_qah_factor
#print axioms Manin.hom_qah_factor
#check Manin.hom_qah_fiber
#print axioms Manin.hom_qah_fiber
#check Manin.hom_qah_finite
#print axioms Manin.hom_qah_finite
#check Manin.hom_qah_generator
#print axioms Manin.hom_qah_generator
#check Manin.hom_qah_height
#print axioms Manin.hom_qah_height
#check Manin.hom_qah_identity
#print axioms Manin.hom_qah_identity
#check Manin.hom_qah_invariant
#print axioms Manin.hom_qah_invariant
#check Manin.hom_qah_isometry
#print axioms Manin.hom_qah_isometry
#check Manin.hom_qah_local
#print axioms Manin.hom_qah_local
#check Manin.hom_qah_metric
#print axioms Manin.hom_qah_metric
#check Manin.hom_qah_minor
#print axioms Manin.hom_qah_minor
#check Manin.hom_qah_move
#print axioms Manin.hom_qah_move
#check Manin.hom_qah_natural
#print axioms Manin.hom_qah_natural
#check Manin.hom_qah_norm
#print axioms Manin.hom_qah_norm
#check Manin.hom_qah_number_field
#print axioms Manin.hom_qah_number_field
#check Manin.hom_qah_overlap
#print axioms Manin.hom_qah_overlap
#check Manin.hom_qah_place
#print axioms Manin.hom_qah_place
#check Manin.hom_qah_product
#print axioms Manin.hom_qah_product
#check Manin.hom_qah_pull
#print axioms Manin.hom_qah_pull
#check Manin.hom_qah_pull_iso
#print axioms Manin.hom_qah_pull_iso
#check Manin.hom_qah_pull_res
#print axioms Manin.hom_qah_pull_res
#check Manin.hom_qah_res
#print axioms Manin.hom_qah_res
#check Manin.hom_qah_row
#print axioms Manin.hom_qah_row
#check Manin.hom_qah_row_map
#print axioms Manin.hom_qah_row_map
#check Manin.hom_qah_rows
#print axioms Manin.hom_qah_rows
#check Manin.hom_qah_section
#print axioms Manin.hom_qah_section
#check Manin.hom_qah_sigma
#print axioms Manin.hom_qah_sigma
#check Manin.hom_qah_signed_map
#print axioms Manin.hom_qah_signed_map
#check Manin.hom_qah_slope
#print axioms Manin.hom_qah_slope
#check Manin.hom_qah_span
#print axioms Manin.hom_qah_span
#check Manin.hom_qah_square
#print axioms Manin.hom_qah_square
#check Manin.hom_qah_stages
#print axioms Manin.hom_qah_stages
#check Manin.hom_qah_tensor
#print axioms Manin.hom_qah_tensor
#check Manin.hom_qah_transition
#print axioms Manin.hom_qah_transition
#check Manin.hom_qah_unimodular
#print axioms Manin.hom_qah_unimodular
#check Manin.hom_qah_value
#print axioms Manin.hom_qah_value
#check Manin.hom_qah_wedge
#print axioms Manin.hom_qah_wedge
#check Manin.layerUnBand_geom
#print axioms Manin.layerUnBand_geom
#check Manin.layerUnBand_induction
#print axioms Manin.layerUnBand_induction
#check Manin.layerUnBand_inv
#print axioms Manin.layerUnBand_inv
#check Manin.layerUnBand_le
#print axioms Manin.layerUnBand_le
#check Manin.layerUnBand_mul
#print axioms Manin.layerUnBand_mul
#check Manin.layerUnBand_nil
#print axioms Manin.layerUnBand_nil
#check Manin.layerUnBand_one
#print axioms Manin.layerUnBand_one
#check Manin.layerUnBand_pow
#print axioms Manin.layerUnBand_pow
#check Manin.layerUnBand_std
#print axioms Manin.layerUnBand_std
#check Manin.layerUnBand_zero
#print axioms Manin.layerUnBand_zero
#check Manin.layerUnBase_coords
#print axioms Manin.layerUnBase_coords
#check Manin.layerUnBase_injective
#print axioms Manin.layerUnBase_injective
#check Manin.layerUnBase_surjective
#print axioms Manin.layerUnBase_surjective
#check Manin.layerUnCong_index
#print axioms Manin.layerUnCong_index
#check Manin.layerUnCong_mem
#print axioms Manin.layerUnCong_mem
#check Manin.layerUnFill_band
#print axioms Manin.layerUnFill_band
#check Manin.layerUnMat_band
#print axioms Manin.layerUnMat_band
#check Manin.layerUnMat_comm
#print axioms Manin.layerUnMat_comm
#check Manin.layerUnMat_inj
#print axioms Manin.layerUnMat_inj
#check Manin.layerUnMat_mk_eq
#print axioms Manin.layerUnMat_mk_eq
#check Manin.layerUnMat_mul
#print axioms Manin.layerUnMat_mul
#check Manin.layerUnMat_one
#print axioms Manin.layerUnMat_one
#check Manin.layerUnMat_ratio
#print axioms Manin.layerUnMat_ratio
#check Manin.layerUnMat_zero
#print axioms Manin.layerUnMat_zero
#check Manin.layerUnPlaceHomeo_apply
#print axioms Manin.layerUnPlaceHomeo_apply
#check Manin.layerUnSub_series
#print axioms Manin.layerUnSub_series
#check Manin.layerUn_apply
#print axioms Manin.layerUn_apply
#check Manin.layerUn_bad_finite
#print axioms Manin.layerUn_bad_finite
#check Manin.layerUn_compact
#print axioms Manin.layerUn_compact
#check Manin.layerUn_compact_model
#print axioms Manin.layerUn_compact_model
#check Manin.layerUn_completed_log
#print axioms Manin.layerUn_completed_log
#check Manin.layerUn_continuous
#print axioms Manin.layerUn_continuous
#check Manin.layerUn_coset_open
#print axioms Manin.layerUn_coset_open
#check Manin.layerUn_digit
#print axioms Manin.layerUn_digit
#check Manin.layerUn_digit_card
#print axioms Manin.layerUn_digit_card
#check Manin.layerUn_exp_base
#print axioms Manin.layerUn_exp_base
#check Manin.layerUn_exp_mem
#print axioms Manin.layerUn_exp_mem
#check Manin.layerUn_gle
#print axioms Manin.layerUn_gle
#check Manin.layerUn_global
#print axioms Manin.layerUn_global
#check Manin.layerUn_group_series
#print axioms Manin.layerUn_group_series
#check Manin.layerUn_haar
#print axioms Manin.layerUn_haar
#check Manin.layerUn_index_mass
#print axioms Manin.layerUn_index_mass
#check Manin.layerUn_locallyCompact
#print axioms Manin.layerUn_locallyCompact
#check Manin.layerUn_log_base
#print axioms Manin.layerUn_log_base
#check Manin.layerUn_log_iff
#print axioms Manin.layerUn_log_iff
#check Manin.layerUn_open
#print axioms Manin.layerUn_open
#check Manin.layerUn_place_index
#print axioms Manin.layerUn_place_index
#check Manin.layerUn_place_mass
#print axioms Manin.layerUn_place_mass
#check Manin.layerUn_range
#print axioms Manin.layerUn_range
#check Manin.layerUn_root_card
#print axioms Manin.layerUn_root_card
#check Manin.layerUn_transvection
#print axioms Manin.layerUn_transvection
#check Manin.unitary_whole_pole_fiber
#print axioms Manin.unitary_whole_pole_fiber
#check Manin.unitary_whole_pole_fiber_classes
#print axioms Manin.unitary_whole_pole_fiber_classes
#check Manin.unitary_hecke_centered_orbit
#print axioms Manin.unitary_hecke_centered_orbit
#check Manin.unitary_hecke_haar_exceptional_mass
#print axioms Manin.unitary_hecke_haar_exceptional_mass
#check Manin.unitary_hecke_haar_orbit
#print axioms Manin.unitary_hecke_haar_orbit
#check Manin.unitary_hecke_l2_mixture
#print axioms Manin.unitary_hecke_l2_mixture
#check Manin.unitary_hecke_slice_limit
#print axioms Manin.unitary_hecke_slice_limit
#check Manin.UnitaryWholeBlockSlot.Geometry.child
#print axioms Manin.UnitaryWholeBlockSlot.Geometry.child
#check Manin.UnitaryWholeBlockSlot.Geometry.class_or_child
#print axioms Manin.UnitaryWholeBlockSlot.Geometry.class_or_child
#check Manin.UnitaryWholeBlockSlot.pole_mass
#print axioms Manin.UnitaryWholeBlockSlot.pole_mass
#check Manin.unitary_whole_block_step
#print axioms Manin.unitary_whole_block_step
#check Manin.unitary_hecke_haar_push
#print axioms Manin.unitary_hecke_haar_push
#check Manin.unitary_hecke_haar_twist
#print axioms Manin.unitary_hecke_haar_twist
#check Manin.unitary_hecke_double_average
#print axioms Manin.unitary_hecke_double_average
#check Manin.unitary_hecke_evaluation_of_haar
#print axioms Manin.unitary_hecke_evaluation_of_haar
#check Manin.unitary_hecke_haar_lift
#print axioms Manin.unitary_hecke_haar_lift
#check Manin.unitary_hecke_root_index_lifts
#print axioms Manin.unitary_hecke_root_index_lifts
#check Manin.unitary_hecke_uniform_constants
#print axioms Manin.unitary_hecke_uniform_constants
#check Manin.unitary_hecke_uniform_of_haar
#print axioms Manin.unitary_hecke_uniform_of_haar
#check Manin.unitary_whole_coordinate_norm
#print axioms Manin.unitary_whole_coordinate_norm
#check Manin.unitary_whole_wedge_cleared_house
#print axioms Manin.unitary_whole_wedge_cleared_house
#check Manin.unitary_whole_wedge_coord_ne_zero
#print axioms Manin.unitary_whole_wedge_coord_ne_zero
#check Manin.unitary_whole_wedge_house
#print axioms Manin.unitary_whole_wedge_house
#check Manin.unitary_whole_wedge_pole_strict
#print axioms Manin.unitary_whole_wedge_pole_strict
#check Manin.unitary_whole_stable_wedge_transport
#print axioms Manin.unitary_whole_stable_wedge_transport
#check Manin.unitary_whole_wedge_annihilator
#print axioms Manin.unitary_whole_wedge_annihilator
#check Manin.unitary_whole_wedge_line_eq_iff
#print axioms Manin.unitary_whole_wedge_line_eq_iff
#check Manin.unitary_whole_wedge_ne_zero
#print axioms Manin.unitary_whole_wedge_ne_zero
#check Manin.unitary_whole_wedge_residual
#print axioms Manin.unitary_whole_wedge_residual
#check Manin.unitary_whole_wedge_right_mul
#print axioms Manin.unitary_whole_wedge_right_mul
#check Manin.unitary_whole_wedge_stabilizer
#print axioms Manin.unitary_whole_wedge_stabilizer
#check Manin.unitary_house_chart_fiber
#print axioms Manin.unitary_house_chart_fiber
#check Manin.unitary_house_chart_multiplicity
#print axioms Manin.unitary_house_chart_multiplicity
#check Manin.unitary_house_cleared_list
#print axioms Manin.unitary_house_cleared_list
#check Manin.unitary_house_insertion_list
#print axioms Manin.unitary_house_insertion_list
#check Manin.unitary_house_matrix_box
#print axioms Manin.unitary_house_matrix_box
#check Manin.unitary_whole_local_coordinate_mem
#print axioms Manin.unitary_whole_local_coordinate_mem
#check Manin.unitary_whole_wedge_local_integral
#print axioms Manin.unitary_whole_wedge_local_integral
#check Manin.pgl2_cusp_affine_match_mass_eq
#print axioms Manin.pgl2_cusp_affine_match_mass_eq
#check Manin.pgl2_cusp_affine_matches_singleton
#print axioms Manin.pgl2_cusp_affine_matches_singleton
#check Manin.pgl2_cusp_affine_zero_mass
#print axioms Manin.pgl2_cusp_affine_zero_mass
#check Manin.pgl2_cusp_contact_primefactor_bound
#print axioms Manin.pgl2_cusp_contact_primefactor_bound
#check Manin.pgl2_cusp_contact_product_bound
#print axioms Manin.pgl2_cusp_contact_product_bound
#check Manin.pgl2_cusp_crt_lines_lattice
#print axioms Manin.pgl2_cusp_crt_lines_lattice
#check Manin.pgl2_cusp_local_lines_iff_lattice
#print axioms Manin.pgl2_cusp_local_lines_iff_lattice
#check Manin.pgl2_cusp_log_loss_uniform
#print axioms Manin.pgl2_cusp_log_loss_uniform
#check Manin.pgl2_cusp_squarefree_crt_slopes
#print axioms Manin.pgl2_cusp_squarefree_crt_slopes
#check Manin.pgl2_cusp_squarefree_dvd_of_prime_dvd
#print axioms Manin.pgl2_cusp_squarefree_dvd_of_prime_dvd
#check Manin.pgl2_cusp_squarefree_slopes_injective
#print axioms Manin.pgl2_cusp_squarefree_slopes_injective
#check Manin.pgl2_cusp_surviving_affine_mass_le
#print axioms Manin.pgl2_cusp_surviving_affine_mass_le
#check Manin.pgl2_cusp_surviving_prime_nonzero
#print axioms Manin.pgl2_cusp_surviving_prime_nonzero
#check Manin.pgl2_cusp_surviving_residue_nonzero
#print axioms Manin.pgl2_cusp_surviving_residue_nonzero
#check Manin.pgl2_cusp_zmod_lines_iff_lattice
#print axioms Manin.pgl2_cusp_zmod_lines_iff_lattice
#check Manin.homQicSheaf
#print axioms Manin.homQicSheaf
#check Manin.homQdiSheaf
#print axioms Manin.homQdiSheaf
#check Manin.homQopRestriction
#print axioms Manin.homQopRestriction
#check Manin.homQopQuotient
#print axioms Manin.homQopQuotient
#check Manin.homQahIso
#print axioms Manin.homQahIso
#check Manin.layerUnPlaceHomeo
#print axioms Manin.layerUnPlaceHomeo
#check Manin.homQsoAction
#print axioms Manin.homQsoAction
#check Manin.homQsoIncOpen
#print axioms Manin.homQsoIncOpen
#check Manin.homQsoJOpen
#print axioms Manin.homQsoJOpen
#check Manin.homQsoKOpen
#print axioms Manin.homQsoKOpen
#check Manin.homQsoSecondLocal
#print axioms Manin.homQsoSecondLocal
#check Manin.homQsoStructSeparated
#print axioms Manin.homQsoStructSeparated
#check Manin.hom_qso_a_ext
#print axioms Manin.hom_qso_a_ext
#check Manin.hom_qso_abs_finite
#print axioms Manin.hom_qso_abs_finite
#check Manin.hom_qso_act
#print axioms Manin.hom_qso_act
#check Manin.hom_qso_act_pi
#print axioms Manin.hom_qso_act_pi
#check Manin.hom_qso_act_point
#print axioms Manin.hom_qso_act_point
#check Manin.hom_qso_adele_act
#print axioms Manin.hom_qso_adele_act
#check Manin.hom_qso_adele_borel
#print axioms Manin.hom_qso_adele_borel
#check Manin.hom_qso_adele_diag
#print axioms Manin.hom_qso_adele_diag
#check Manin.hom_qso_adele_ext
#print axioms Manin.hom_qso_adele_ext
#check Manin.hom_qso_adele_group_val
#print axioms Manin.hom_qso_adele_group_val
#check Manin.hom_qso_adele_integral
#print axioms Manin.hom_qso_adele_integral
#check Manin.hom_qso_adele_pts_val
#print axioms Manin.hom_qso_adele_pts_val
#check Manin.hom_qso_adele_second
#print axioms Manin.hom_qso_adele_second
#check Manin.hom_qso_adelic_borel
#print axioms Manin.hom_qso_adelic_borel
#check Manin.hom_qso_adelic_component
#print axioms Manin.hom_qso_adelic_component
#check Manin.hom_qso_b_ext
#print axioms Manin.hom_qso_b_ext
#check Manin.hom_qso_chart_comp
#print axioms Manin.hom_qso_chart_comp
#check Manin.hom_qso_chart_delta
#print axioms Manin.hom_qso_chart_delta
#check Manin.hom_qso_chart_eta
#print axioms Manin.hom_qso_chart_eta
#check Manin.hom_qso_chart_exists
#print axioms Manin.hom_qso_chart_exists
#check Manin.hom_qso_chart_ext
#print axioms Manin.hom_qso_chart_ext
#check Manin.hom_qso_chart_ring
#print axioms Manin.hom_qso_chart_ring
#check Manin.hom_qso_cover_map
#print axioms Manin.hom_qso_cover_map
#check Manin.hom_qso_delta_eq
#print axioms Manin.hom_qso_delta_eq
#check Manin.hom_qso_delta_map
#print axioms Manin.hom_qso_delta_map
#check Manin.hom_qso_descend
#print axioms Manin.hom_qso_descend
#check Manin.hom_qso_det
#print axioms Manin.hom_qso_det
#check Manin.hom_qso_diag_chart
#print axioms Manin.hom_qso_diag_chart
#check Manin.hom_qso_ev_continuous
#print axioms Manin.hom_qso_ev_continuous
#check Manin.hom_qso_ev_principal
#print axioms Manin.hom_qso_ev_principal
#check Manin.hom_qso_eval_det
#print axioms Manin.hom_qso_eval_det
#check Manin.hom_qso_eval_gen
#print axioms Manin.hom_qso_eval_gen
#check Manin.hom_qso_eval_trace
#print axioms Manin.hom_qso_eval_trace
#check Manin.hom_qso_fiber
#print axioms Manin.hom_qso_fiber
#check Manin.hom_qso_field_pts
#print axioms Manin.hom_qso_field_pts
#check Manin.hom_qso_fun_span
#print axioms Manin.hom_qso_fun_span
#check Manin.hom_qso_inc_over
#print axioms Manin.hom_qso_inc_over
#check Manin.hom_qso_inc_point
#print axioms Manin.hom_qso_inc_point
#check Manin.hom_qso_integral
#print axioms Manin.hom_qso_integral
#check Manin.hom_qso_integral_place
#print axioms Manin.hom_qso_integral_place
#check Manin.hom_qso_inv_base
#print axioms Manin.hom_qso_inv_base
#check Manin.hom_qso_inv_comp
#print axioms Manin.hom_qso_inv_comp
#check Manin.hom_qso_inv_fun
#print axioms Manin.hom_qso_inv_fun
#check Manin.hom_qso_inv_kappa
#print axioms Manin.hom_qso_inv_kappa
#check Manin.hom_qso_inv_pt
#print axioms Manin.hom_qso_inv_pt
#check Manin.hom_qso_inv_unit
#print axioms Manin.hom_qso_inv_unit
#check Manin.hom_qso_iso_exists
#print axioms Manin.hom_qso_iso_exists
#check Manin.hom_qso_iso_inc
#print axioms Manin.hom_qso_iso_inc
#check Manin.hom_qso_iso_over
#print axioms Manin.hom_qso_iso_over
#check Manin.hom_qso_iso_point
#print axioms Manin.hom_qso_iso_point
#check Manin.hom_qso_j_point
#print axioms Manin.hom_qso_j_point
#check Manin.hom_qso_j_range
#print axioms Manin.hom_qso_j_range
#check Manin.hom_qso_k_cover
#print axioms Manin.hom_qso_k_cover
#check Manin.hom_qso_k_inc
#print axioms Manin.hom_qso_k_inc
#check Manin.hom_qso_kappa_coord
#print axioms Manin.hom_qso_kappa_coord
#check Manin.hom_qso_kappa_eq
#print axioms Manin.hom_qso_kappa_eq
#check Manin.hom_qso_kappa_inv
#print axioms Manin.hom_qso_kappa_inv
#check Manin.hom_qso_kappa_loc
#print axioms Manin.hom_qso_kappa_loc
#check Manin.hom_qso_kappa_range
#print axioms Manin.hom_qso_kappa_range
#check Manin.hom_qso_kernel_square
#print axioms Manin.hom_qso_kernel_square
#check Manin.hom_qso_laurent_eval
#print axioms Manin.hom_qso_laurent_eval
#check Manin.hom_qso_laurent_ext
#print axioms Manin.hom_qso_laurent_ext
#check Manin.hom_qso_lift_orb
#print axioms Manin.hom_qso_lift_orb
#check Manin.hom_qso_loc_inverse
#print axioms Manin.hom_qso_loc_inverse
#check Manin.hom_qso_local_borel
#print axioms Manin.hom_qso_local_borel
#check Manin.hom_qso_local_transitive
#print axioms Manin.hom_qso_local_transitive
#check Manin.hom_qso_map_act
#print axioms Manin.hom_qso_map_act
#check Manin.hom_qso_map_trace
#print axioms Manin.hom_qso_map_trace
#check Manin.hom_qso_meet
#print axioms Manin.hom_qso_meet
#check Manin.hom_qso_mk_ev
#print axioms Manin.hom_qso_mk_ev
#check Manin.hom_qso_model_field
#print axioms Manin.hom_qso_model_field
#check Manin.hom_qso_model_square
#print axioms Manin.hom_qso_model_square
#check Manin.hom_qso_n_act
#print axioms Manin.hom_qso_n_act
#check Manin.hom_qso_n_entry
#print axioms Manin.hom_qso_n_entry
#check Manin.hom_qso_n_ext
#print axioms Manin.hom_qso_n_ext
#check Manin.hom_qso_n_map
#print axioms Manin.hom_qso_n_map
#check Manin.hom_qso_n_one
#print axioms Manin.hom_qso_n_one
#check Manin.hom_qso_n_orb
#print axioms Manin.hom_qso_n_orb
#check Manin.hom_qso_n_rank
#print axioms Manin.hom_qso_n_rank
#check Manin.hom_qso_of_pt_base
#print axioms Manin.hom_qso_of_pt_base
#check Manin.hom_qso_of_pt_comp
#print axioms Manin.hom_qso_of_pt_comp
#check Manin.hom_qso_of_pt_eta
#print axioms Manin.hom_qso_of_pt_eta
#check Manin.hom_qso_of_pt_map
#print axioms Manin.hom_qso_of_pt_map
#check Manin.hom_qso_of_sl_base
#print axioms Manin.hom_qso_of_sl_base
#check Manin.hom_qso_of_sl_comp
#print axioms Manin.hom_qso_of_sl_comp
#check Manin.hom_qso_of_sl_eta
#print axioms Manin.hom_qso_of_sl_eta
#check Manin.hom_qso_of_sl_map
#print axioms Manin.hom_qso_of_sl_map
#check Manin.hom_qso_orb_map
#print axioms Manin.hom_qso_orb_map
#check Manin.hom_qso_orb_mul
#print axioms Manin.hom_qso_orb_mul
#check Manin.hom_qso_orb_torus
#print axioms Manin.hom_qso_orb_torus
#check Manin.hom_qso_orb_val
#print axioms Manin.hom_qso_orb_val
#check Manin.hom_qso_pi_over
#print axioms Manin.hom_qso_pi_over
#check Manin.hom_qso_pi_point
#print axioms Manin.hom_qso_pi_point
#check Manin.hom_qso_point_over
#print axioms Manin.hom_qso_point_over
#check Manin.hom_qso_prod_square
#print axioms Manin.hom_qso_prod_square
#check Manin.hom_qso_proj_over
#print axioms Manin.hom_qso_proj_over
#check Manin.hom_qso_proj_point
#print axioms Manin.hom_qso_proj_point
#check Manin.hom_qso_pt_eqs
#print axioms Manin.hom_qso_pt_eqs
#check Manin.hom_qso_pt_ext
#print axioms Manin.hom_qso_pt_ext
#check Manin.hom_qso_pt_map_apply
#print axioms Manin.hom_qso_pt_map_apply
#check Manin.hom_qso_pt_map_map
#print axioms Manin.hom_qso_pt_map_map
#check Manin.hom_qso_quotient
#print axioms Manin.hom_qso_quotient
#check Manin.hom_qso_restricted_borel
#print axioms Manin.hom_qso_restricted_borel
#check Manin.hom_qso_restricted_second
#print axioms Manin.hom_qso_restricted_second
#check Manin.hom_qso_rho_point
#print axioms Manin.hom_qso_rho_point
#check Manin.hom_qso_sec_pi
#print axioms Manin.hom_qso_sec_pi
#check Manin.hom_qso_sl_map_map
#print axioms Manin.hom_qso_sl_map_map
#check Manin.hom_qso_slpt_over
#print axioms Manin.hom_qso_slpt_over
#check Manin.hom_qso_spec_square
#print axioms Manin.hom_qso_spec_square
#check Manin.hom_qso_stabilizer
#print axioms Manin.hom_qso_stabilizer
#check Manin.hom_qso_stabilizer_scheme
#print axioms Manin.hom_qso_stabilizer_scheme
#check Manin.hom_qso_stage_cover
#print axioms Manin.hom_qso_stage_cover
#check Manin.hom_qso_stage_le
#print axioms Manin.hom_qso_stage_le
#check Manin.hom_qso_stage_range
#print axioms Manin.hom_qso_stage_range
#check Manin.hom_qso_to_model
#print axioms Manin.hom_qso_to_model
#check Manin.hom_qso_to_model_square
#print axioms Manin.hom_qso_to_model_square
#check Manin.hom_qso_torsor
#print axioms Manin.hom_qso_torsor
#check Manin.hom_qso_torus_injective
#print axioms Manin.hom_qso_torus_injective
#check Manin.hom_qso_torus_map
#print axioms Manin.hom_qso_torus_map
#check Manin.hom_qso_torus_mul
#print axioms Manin.hom_qso_torus_mul
#check Manin.hom_qso_triv
#print axioms Manin.hom_qso_triv
#check Manin.hom_qso_two_covers
#print axioms Manin.hom_qso_two_covers
#check Manin.hom_qso_u_quotient
#print axioms Manin.hom_qso_u_quotient
#check Manin.hom_qso_u_torsor
#print axioms Manin.hom_qso_u_torsor
#check Manin.hom_qso_u_triv
#print axioms Manin.hom_qso_u_triv
#check Manin.hom_qso_unit_map
#print axioms Manin.hom_qso_unit_map
#check Manin.hom_qso_unit_val
#print axioms Manin.hom_qso_unit_val
#check Manin.hom_qso_upts_act
#print axioms Manin.hom_qso_upts_act
#check Manin.hom_qso_upts_map
#print axioms Manin.hom_qso_upts_map
#check Manin.hom_qso_upts_proj
#print axioms Manin.hom_qso_upts_proj
#check Manin.hom_qso_upts_val
#print axioms Manin.hom_qso_upts_val
#check Manin.hom_qso_uv_delta
#print axioms Manin.hom_qso_uv_delta
#check Manin.hom_qso_uv_entry
#print axioms Manin.hom_qso_uv_entry
#check Manin.hom_qso_uv_glue
#print axioms Manin.hom_qso_uv_glue
#check Manin.hom_qso_uv_map
#print axioms Manin.hom_qso_uv_map
#check Manin.hom_qso_uv_n
#print axioms Manin.hom_qso_uv_n
#check Manin.hom_qso_uv_trans
#print axioms Manin.hom_qso_uv_trans
#check Manin.hom_qso_vpt_over
#print axioms Manin.hom_qso_vpt_over
#check Manin.hom_qso_xpt_comp
#print axioms Manin.hom_qso_xpt_comp
#check Manin.hom_qso_xpt_eq
#print axioms Manin.hom_qso_xpt_eq
#check Manin.homQtmFieldCountable
#print axioms Manin.homQtmFieldCountable
#check Manin.homQtmGlobalCountable
#print axioms Manin.homQtmGlobalCountable
#check Manin.homQtmRationalCountable
#print axioms Manin.homQtmRationalCountable
#check Manin.homQtmUnitsSigma
#print axioms Manin.homQtmUnitsSigma
#check Manin.hom_qtm_abs_principal
#print axioms Manin.hom_qtm_abs_principal
#check Manin.hom_qtm_abs_valued
#print axioms Manin.hom_qtm_abs_valued
#check Manin.hom_qtm_arch_map
#print axioms Manin.hom_qtm_arch_map
#check Manin.hom_qtm_arch_measurable
#print axioms Manin.hom_qtm_arch_measurable
#check Manin.hom_qtm_arch_norm
#print axioms Manin.hom_qtm_arch_norm
#check Manin.hom_qtm_arg_injective
#print axioms Manin.hom_qtm_arg_injective
#check Manin.hom_qtm_class_card
#print axioms Manin.hom_qtm_class_card
#check Manin.hom_qtm_class_rep
#print axioms Manin.hom_qtm_class_rep
#check Manin.hom_qtm_class_tendsto
#print axioms Manin.hom_qtm_class_tendsto
#check Manin.hom_qtm_complex_preserving
#print axioms Manin.hom_qtm_complex_preserving
#check Manin.hom_qtm_cone_card
#print axioms Manin.hom_qtm_cone_card
#check Manin.hom_qtm_cone_value
#print axioms Manin.hom_qtm_cone_value
#check Manin.hom_qtm_coord_embedding
#print axioms Manin.hom_qtm_coord_embedding
#check Manin.hom_qtm_coord_measurable
#print axioms Manin.hom_qtm_coord_measurable
#check Manin.hom_qtm_coord_mul
#print axioms Manin.hom_qtm_coord_mul
#check Manin.hom_qtm_coord_norm
#print axioms Manin.hom_qtm_coord_norm
#check Manin.hom_qtm_count_tendsto
#print axioms Manin.hom_qtm_count_tendsto
#check Manin.hom_qtm_covolume
#print axioms Manin.hom_qtm_covolume
#check Manin.hom_qtm_cut_integral
#print axioms Manin.hom_qtm_cut_integral
#check Manin.hom_qtm_cut_measurable
#print axioms Manin.hom_qtm_cut_measurable
#check Manin.hom_qtm_cut_shift
#print axioms Manin.hom_qtm_cut_shift
#check Manin.hom_qtm_different_discr
#print axioms Manin.hom_qtm_different_discr
#check Manin.hom_qtm_different_prod
#print axioms Manin.hom_qtm_different_prod
#check Manin.hom_qtm_disintegration
#print axioms Manin.hom_qtm_disintegration
#check Manin.hom_qtm_domain_mass
#print axioms Manin.hom_qtm_domain_mass
#check Manin.hom_qtm_domain_measurable
#print axioms Manin.hom_qtm_domain_measurable
#check Manin.hom_qtm_domain_unique
#print axioms Manin.hom_qtm_domain_unique
#check Manin.hom_qtm_dual_basis
#print axioms Manin.hom_qtm_dual_basis
#check Manin.hom_qtm_euler_series
#print axioms Manin.hom_qtm_euler_series
#check Manin.hom_qtm_fundamental
#print axioms Manin.hom_qtm_fundamental
#check Manin.hom_qtm_glue_apply
#print axioms Manin.hom_qtm_glue_apply
#check Manin.hom_qtm_glue_complex
#print axioms Manin.hom_qtm_glue_complex
#check Manin.hom_qtm_glue_map
#print axioms Manin.hom_qtm_glue_map
#check Manin.hom_qtm_glue_measurable
#print axioms Manin.hom_qtm_glue_measurable
#check Manin.hom_qtm_glue_real
#print axioms Manin.hom_qtm_glue_real
#check Manin.hom_qtm_ideal_exists
#print axioms Manin.hom_qtm_ideal_exists
#check Manin.hom_qtm_ideal_ext
#print axioms Manin.hom_qtm_ideal_ext
#check Manin.hom_qtm_ideal_idele
#print axioms Manin.hom_qtm_ideal_idele
#check Manin.hom_qtm_ideal_mul
#print axioms Manin.hom_qtm_ideal_mul
#check Manin.hom_qtm_ideal_one
#print axioms Manin.hom_qtm_ideal_one
#check Manin.hom_qtm_ideal_unique
#print axioms Manin.hom_qtm_ideal_unique
#check Manin.hom_qtm_infinite_value
#print axioms Manin.hom_qtm_infinite_value
#check Manin.hom_qtm_mass_one
#print axioms Manin.hom_qtm_mass_one
#check Manin.hom_qtm_mixed_measurable
#print axioms Manin.hom_qtm_mixed_measurable
#check Manin.hom_qtm_mixed_mul
#print axioms Manin.hom_qtm_mixed_mul
#check Manin.hom_qtm_mixed_ne
#print axioms Manin.hom_qtm_mixed_ne
#check Manin.hom_qtm_mixed_norm
#print axioms Manin.hom_qtm_mixed_norm
#check Manin.hom_qtm_norm_domain_measurable
#print axioms Manin.hom_qtm_norm_domain_measurable
#check Manin.hom_qtm_norm_domain_unique
#print axioms Manin.hom_qtm_norm_domain_unique
#check Manin.hom_qtm_norm_finite
#print axioms Manin.hom_qtm_norm_finite
#check Manin.hom_qtm_number_field
#print axioms Manin.hom_qtm_number_field
#check Manin.hom_qtm_orbit_identity
#print axioms Manin.hom_qtm_orbit_identity
#check Manin.hom_qtm_piece_integral
#print axioms Manin.hom_qtm_piece_integral
#check Manin.hom_qtm_piece_measurable
#print axioms Manin.hom_qtm_piece_measurable
#check Manin.hom_qtm_point_eq
#print axioms Manin.hom_qtm_point_eq
#check Manin.hom_qtm_point_iff
#print axioms Manin.hom_qtm_point_iff
#check Manin.hom_qtm_point_measurable
#print axioms Manin.hom_qtm_point_measurable
#check Manin.hom_qtm_point_mem
#print axioms Manin.hom_qtm_point_mem
#check Manin.hom_qtm_point_mul
#print axioms Manin.hom_qtm_point_mul
#check Manin.hom_qtm_principal_apply
#print axioms Manin.hom_qtm_principal_apply
#check Manin.hom_qtm_principal_injective
#print axioms Manin.hom_qtm_principal_injective
#check Manin.hom_qtm_principal_log
#print axioms Manin.hom_qtm_principal_log
#check Manin.hom_qtm_rational
#print axioms Manin.hom_qtm_rational
#check Manin.hom_qtm_rational_stab
#print axioms Manin.hom_qtm_rational_stab
#check Manin.hom_qtm_real_preserving
#print axioms Manin.hom_qtm_real_preserving
#check Manin.hom_qtm_rep_ne
#print axioms Manin.hom_qtm_rep_ne
#check Manin.hom_qtm_reps_measurable
#print axioms Manin.hom_qtm_reps_measurable
#check Manin.hom_qtm_reps_scale
#print axioms Manin.hom_qtm_reps_scale
#check Manin.hom_qtm_reps_smul
#print axioms Manin.hom_qtm_reps_smul
#check Manin.hom_qtm_reps_torsion
#print axioms Manin.hom_qtm_reps_torsion
#check Manin.hom_qtm_reps_unique
#print axioms Manin.hom_qtm_reps_unique
#check Manin.hom_qtm_reps_volume
#print axioms Manin.hom_qtm_reps_volume
#check Manin.hom_qtm_residue
#print axioms Manin.hom_qtm_residue
#check Manin.hom_qtm_residue_pos
#print axioms Manin.hom_qtm_residue_pos
#check Manin.hom_qtm_residue_tendsto
#print axioms Manin.hom_qtm_residue_tendsto
#check Manin.hom_qtm_residue_value
#print axioms Manin.hom_qtm_residue_value
#check Manin.hom_qtm_stage_log
#print axioms Manin.hom_qtm_stage_log
#check Manin.hom_qtm_tail_value
#print axioms Manin.hom_qtm_tail_value
#check Manin.hom_qtm_torsion_preserving
#print axioms Manin.hom_qtm_torsion_preserving
#check Manin.hom_qtm_unit
#print axioms Manin.hom_qtm_unit
#check Manin.hom_qtm_unit_smul_measurable
#print axioms Manin.hom_qtm_unit_smul_measurable
#check Manin.hom_qtm_units_density
#print axioms Manin.hom_qtm_units_density
#check Manin.hom_qtm_units_map
#print axioms Manin.hom_qtm_units_map
#check Manin.hom_qtm_zpow_injective
#print axioms Manin.hom_qtm_zpow_injective
#check Manin.homQabGroup
#print axioms Manin.homQabGroup
#check Manin.hom_qab_act_laws
#print axioms Manin.hom_qab_act_laws
#check Manin.hom_qab_away
#print axioms Manin.hom_qab_away
#check Manin.hom_qab_az_base
#print axioms Manin.hom_qab_az_base
#check Manin.hom_qab_az_op
#print axioms Manin.hom_qab_az_op
#check Manin.hom_qab_az_pro
#print axioms Manin.hom_qab_az_pro
#check Manin.hom_qab_az_tensor
#print axioms Manin.hom_qab_az_tensor
#check Manin.hom_qab_cancel_tmul
#print axioms Manin.hom_qab_cancel_tmul
#check Manin.hom_qab_chart_section
#print axioms Manin.hom_qab_chart_section
#check Manin.hom_qab_chart_section'
#print axioms Manin.hom_qab_chart_section'
#check Manin.hom_qab_class_eq
#print axioms Manin.hom_qab_class_eq
#check Manin.hom_qab_comparison
#print axioms Manin.hom_qab_comparison
#check Manin.hom_qab_comparison_iff
#print axioms Manin.hom_qab_comparison_iff
#check Manin.hom_qab_congr_base_tmul
#print axioms Manin.hom_qab_congr_base_tmul
#check Manin.hom_qab_constant
#print axioms Manin.hom_qab_constant
#check Manin.hom_qab_det
#print axioms Manin.hom_qab_det
#check Manin.hom_qab_dual_basis
#print axioms Manin.hom_qab_dual_basis
#check Manin.hom_qab_end_base
#print axioms Manin.hom_qab_end_base
#check Manin.hom_qab_end_base_tmul
#print axioms Manin.hom_qab_end_base_tmul
#check Manin.hom_qab_end_basis
#print axioms Manin.hom_qab_end_basis
#check Manin.hom_qab_end_tensor
#print axioms Manin.hom_qab_end_tensor
#check Manin.hom_qab_eqv_base
#print axioms Manin.hom_qab_eqv_base
#check Manin.hom_qab_eqv_end
#print axioms Manin.hom_qab_eqv_end
#check Manin.hom_qab_eqv_of_equiv
#print axioms Manin.hom_qab_eqv_of_equiv
#check Manin.hom_qab_eqv_op
#print axioms Manin.hom_qab_eqv_op
#check Manin.hom_qab_eqv_op_mul
#print axioms Manin.hom_qab_eqv_op_mul
#check Manin.hom_qab_eqv_symm
#print axioms Manin.hom_qab_eqv_symm
#check Manin.hom_qab_eqv_tensor
#print axioms Manin.hom_qab_eqv_tensor
#check Manin.hom_qab_eqv_trans
#print axioms Manin.hom_qab_eqv_trans
#check Manin.hom_qab_eval_base
#print axioms Manin.hom_qab_eval_base
#check Manin.hom_qab_eval_raw
#print axioms Manin.hom_qab_eval_raw
#check Manin.hom_qab_fst_local
#print axioms Manin.hom_qab_fst_local
#check Manin.hom_qab_generator
#print axioms Manin.hom_qab_generator
#check Manin.hom_qab_glue_finite
#print axioms Manin.hom_qab_glue_finite
#check Manin.hom_qab_glue_projective
#print axioms Manin.hom_qab_glue_projective
#check Manin.hom_qab_injective
#print axioms Manin.hom_qab_injective
#check Manin.hom_qab_injective_aux
#print axioms Manin.hom_qab_injective_aux
#check Manin.hom_qab_lift_base
#print axioms Manin.hom_qab_lift_base
#check Manin.hom_qab_lift_one
#print axioms Manin.hom_qab_lift_one
#check Manin.hom_qab_lift_three
#print axioms Manin.hom_qab_lift_three
#check Manin.hom_qab_lift_two
#print axioms Manin.hom_qab_lift_two
#check Manin.hom_qab_lift_zero
#print axioms Manin.hom_qab_lift_zero
#check Manin.hom_qab_local_end
#print axioms Manin.hom_qab_local_end
#check Manin.hom_qab_local_fg
#print axioms Manin.hom_qab_local_fg
#check Manin.hom_qab_local_mk
#print axioms Manin.hom_qab_local_mk
#check Manin.hom_qab_map_algebra
#print axioms Manin.hom_qab_map_algebra
#check Manin.hom_qab_map_comp
#print axioms Manin.hom_qab_map_comp
#check Manin.hom_qab_map_id
#print axioms Manin.hom_qab_map_id
#check Manin.hom_qab_mem_cover
#print axioms Manin.hom_qab_mem_cover
#check Manin.hom_qab_mul_of_tmul
#print axioms Manin.hom_qab_mul_of_tmul
#check Manin.hom_qab_noether
#print axioms Manin.hom_qab_noether
#check Manin.hom_qab_number_field
#print axioms Manin.hom_qab_number_field
#check Manin.hom_qab_orbit_identity
#print axioms Manin.hom_qab_orbit_identity
#check Manin.hom_qab_overlap
#print axioms Manin.hom_qab_overlap
#check Manin.hom_qab_overlap_ne
#print axioms Manin.hom_qab_overlap_ne
#check Manin.hom_qab_patch
#print axioms Manin.hom_qab_patch
#check Manin.hom_qab_patch_iso
#print axioms Manin.hom_qab_patch_iso
#check Manin.hom_qab_patch_local
#print axioms Manin.hom_qab_patch_local
#check Manin.hom_qab_plane_base
#print axioms Manin.hom_qab_plane_base
#check Manin.hom_qab_plane_constant
#print axioms Manin.hom_qab_plane_constant
#check Manin.hom_qab_plane_ext
#print axioms Manin.hom_qab_plane_ext
#check Manin.hom_qab_plane_q
#print axioms Manin.hom_qab_plane_q
#check Manin.hom_qab_plane_s
#print axioms Manin.hom_qab_plane_s
#check Manin.hom_qab_point_base
#print axioms Manin.hom_qab_point_base
#check Manin.hom_qab_point_bijective
#print axioms Manin.hom_qab_point_bijective
#check Manin.hom_qab_point_eq
#print axioms Manin.hom_qab_point_eq
#check Manin.hom_qab_point_map
#print axioms Manin.hom_qab_point_map
#check Manin.hom_qab_poly_gen
#print axioms Manin.hom_qab_poly_gen
#check Manin.hom_qab_primitive_localization
#print axioms Manin.hom_qab_primitive_localization
#check Manin.hom_qab_primitive_ufd
#print axioms Manin.hom_qab_primitive_ufd
#check Manin.hom_qab_pro_base
#print axioms Manin.hom_qab_pro_base
#check Manin.hom_qab_pro_of_generator
#print axioms Manin.hom_qab_pro_of_generator
#check Manin.hom_qab_pro_pi
#print axioms Manin.hom_qab_pro_pi
#check Manin.hom_qab_pro_self
#print axioms Manin.hom_qab_pro_self
#check Manin.hom_qab_pro_tensor
#print axioms Manin.hom_qab_pro_tensor
#check Manin.hom_qab_quotient_iff
#print axioms Manin.hom_qab_quotient_iff
#check Manin.hom_qab_ring_ext
#print axioms Manin.hom_qab_ring_ext
#check Manin.hom_qab_scheme_over
#print axioms Manin.hom_qab_scheme_over
#check Manin.hom_qab_scheme_point
#print axioms Manin.hom_qab_scheme_point
#check Manin.hom_qab_section
#print axioms Manin.hom_qab_section
#check Manin.hom_qab_snd_local
#print axioms Manin.hom_qab_snd_local
#check Manin.hom_qab_split
#print axioms Manin.hom_qab_split
#check Manin.hom_qab_trace
#print axioms Manin.hom_qab_trace
#check Manin.hom_qga_act_mul
#print axioms Manin.hom_qga_act_mul
#check Manin.hom_qga_act_one
#print axioms Manin.hom_qga_act_one
#check Manin.hom_qga_act_pre
#print axioms Manin.hom_qga_act_pre
#check Manin.hom_qga_action
#print axioms Manin.hom_qga_action
#check Manin.hom_qga_action_mul
#print axioms Manin.hom_qga_action_mul
#check Manin.hom_qga_action_one
#print axioms Manin.hom_qga_action_one
#check Manin.hom_qga_anti
#print axioms Manin.hom_qga_anti
#check Manin.hom_qga_anti_base
#print axioms Manin.hom_qga_anti_base
#check Manin.hom_qga_anti_mul
#print axioms Manin.hom_qga_anti_mul
#check Manin.hom_qga_anti_one
#print axioms Manin.hom_qga_anti_one
#check Manin.hom_qga_back
#print axioms Manin.hom_qga_back
#check Manin.hom_qga_base
#print axioms Manin.hom_qga_base
#check Manin.hom_qga_basic
#print axioms Manin.hom_qga_basic
#check Manin.hom_qga_cartier_fiber
#print axioms Manin.hom_qga_cartier_fiber
#check Manin.hom_qga_change
#print axioms Manin.hom_qga_change
#check Manin.hom_qga_chart
#print axioms Manin.hom_qga_chart
#check Manin.hom_qga_compare
#print axioms Manin.hom_qga_compare
#check Manin.hom_qga_compare_pull
#print axioms Manin.hom_qga_compare_pull
#check Manin.hom_qga_compare_val
#print axioms Manin.hom_qga_compare_val
#check Manin.hom_qga_coordinate
#print axioms Manin.hom_qga_coordinate
#check Manin.hom_qga_cover
#print axioms Manin.hom_qga_cover
#check Manin.hom_qga_delta
#print axioms Manin.hom_qga_delta
#check Manin.hom_qga_delta_coord
#print axioms Manin.hom_qga_delta_coord
#check Manin.hom_qga_den_base
#print axioms Manin.hom_qga_den_base
#check Manin.hom_qga_den_mul
#print axioms Manin.hom_qga_den_mul
#check Manin.hom_qga_den_one
#print axioms Manin.hom_qga_den_one
#check Manin.hom_qga_den_res
#print axioms Manin.hom_qga_den_res
#check Manin.hom_qga_den_self
#print axioms Manin.hom_qga_den_self
#check Manin.hom_qga_diagonal
#print axioms Manin.hom_qga_diagonal
#check Manin.hom_qga_equation
#print axioms Manin.hom_qga_equation
#check Manin.hom_qga_equivariant
#print axioms Manin.hom_qga_equivariant
#check Manin.hom_qga_eval
#print axioms Manin.hom_qga_eval
#check Manin.hom_qga_eval_u
#print axioms Manin.hom_qga_eval_u
#check Manin.hom_qga_eval_v
#print axioms Manin.hom_qga_eval_v
#check Manin.hom_qga_exists
#print axioms Manin.hom_qga_exists
#check Manin.hom_qga_factor
#print axioms Manin.hom_qga_factor
#check Manin.hom_qga_fiber
#print axioms Manin.hom_qga_fiber
#check Manin.hom_qga_field
#print axioms Manin.hom_qga_field
#check Manin.hom_qga_field_den
#print axioms Manin.hom_qga_field_den
#check Manin.hom_qga_field_factor
#print axioms Manin.hom_qga_field_factor
#check Manin.hom_qga_fst
#print axioms Manin.hom_qga_fst
#check Manin.hom_qga_ideal
#print axioms Manin.hom_qga_ideal
#check Manin.hom_qga_inj
#print axioms Manin.hom_qga_inj
#check Manin.hom_qga_insert
#print axioms Manin.hom_qga_insert
#check Manin.hom_qga_invariant
#print axioms Manin.hom_qga_invariant
#check Manin.hom_qga_inverse
#print axioms Manin.hom_qga_inverse
#check Manin.hom_qga_law_ext
#print axioms Manin.hom_qga_law_ext
#check Manin.hom_qga_linear
#print axioms Manin.hom_qga_linear
#check Manin.hom_qga_linear_base
#print axioms Manin.hom_qga_linear_base
#check Manin.hom_qga_linear_mul
#print axioms Manin.hom_qga_linear_mul
#check Manin.hom_qga_linear_one
#print axioms Manin.hom_qga_linear_one
#check Manin.hom_qga_local
#print axioms Manin.hom_qga_local
#check Manin.hom_qga_local_eq
#print axioms Manin.hom_qga_local_eq
#check Manin.hom_qga_map
#print axioms Manin.hom_qga_map
#check Manin.hom_qga_map_comp
#print axioms Manin.hom_qga_map_comp
#check Manin.hom_qga_map_id
#print axioms Manin.hom_qga_map_id
#check Manin.hom_qga_map_row
#print axioms Manin.hom_qga_map_row
#check Manin.hom_qga_map_step
#print axioms Manin.hom_qga_map_step
#check Manin.hom_qga_moves
#print axioms Manin.hom_qga_moves
#check Manin.hom_qga_moves_pre
#print axioms Manin.hom_qga_moves_pre
#check Manin.hom_qga_moves_step
#print axioms Manin.hom_qga_moves_step
#check Manin.hom_qga_mul
#print axioms Manin.hom_qga_mul
#check Manin.hom_qga_natural
#print axioms Manin.hom_qga_natural
#check Manin.hom_qga_normal
#print axioms Manin.hom_qga_normal
#check Manin.hom_qga_normalized
#print axioms Manin.hom_qga_normalized
#check Manin.hom_qga_on
#print axioms Manin.hom_qga_on
#check Manin.hom_qga_one
#print axioms Manin.hom_qga_one
#check Manin.hom_qga_over
#print axioms Manin.hom_qga_over
#check Manin.hom_qga_pair_step
#print axioms Manin.hom_qga_pair_step
#check Manin.hom_qga_patch_from_equality
#print axioms Manin.hom_qga_patch_from_equality
#check Manin.hom_qga_patch_mul
#print axioms Manin.hom_qga_patch_mul
#check Manin.hom_qga_patch_pre
#print axioms Manin.hom_qga_patch_pre
#check Manin.hom_qga_patch_right
#print axioms Manin.hom_qga_patch_right
#check Manin.hom_qga_patch_step
#print axioms Manin.hom_qga_patch_step
#check Manin.hom_qga_patch_unique
#print axioms Manin.hom_qga_patch_unique
#check Manin.hom_qga_point_base
#print axioms Manin.hom_qga_point_base
#check Manin.hom_qga_point_pre
#print axioms Manin.hom_qga_point_pre
#check Manin.hom_qga_post
#print axioms Manin.hom_qga_post
#check Manin.hom_qga_power
#print axioms Manin.hom_qga_power
#check Manin.hom_qga_pre
#print axioms Manin.hom_qga_pre
#check Manin.hom_qga_product
#print axioms Manin.hom_qga_product
#check Manin.hom_qga_pull
#print axioms Manin.hom_qga_pull
#check Manin.hom_qga_pull_chain
#print axioms Manin.hom_qga_pull_chain
#check Manin.hom_qga_pull_chart
#print axioms Manin.hom_qga_pull_chart
#check Manin.hom_qga_pull_frame
#print axioms Manin.hom_qga_pull_frame
#check Manin.hom_qga_pull_frame_res
#print axioms Manin.hom_qga_pull_frame_res
#check Manin.hom_qga_pull_law
#print axioms Manin.hom_qga_pull_law
#check Manin.hom_qga_pull_res
#print axioms Manin.hom_qga_pull_res
#check Manin.hom_qga_read
#print axioms Manin.hom_qga_read
#check Manin.hom_qga_reframe
#print axioms Manin.hom_qga_reframe
#check Manin.hom_qga_reindex
#print axioms Manin.hom_qga_reindex
#check Manin.hom_qga_reindex_comp
#print axioms Manin.hom_qga_reindex_comp
#check Manin.hom_qga_relative
#print axioms Manin.hom_qga_relative
#check Manin.hom_qga_res_app
#print axioms Manin.hom_qga_res_app
#check Manin.hom_qga_right_points
#print axioms Manin.hom_qga_right_points
#check Manin.hom_qga_ring
#print axioms Manin.hom_qga_ring
#check Manin.hom_qga_row
#print axioms Manin.hom_qga_row
#check Manin.hom_qga_same
#print axioms Manin.hom_qga_same
#check Manin.hom_qga_scale_base
#print axioms Manin.hom_qga_scale_base
#check Manin.hom_qga_scale_mul
#print axioms Manin.hom_qga_scale_mul
#check Manin.hom_qga_send
#print axioms Manin.hom_qga_send
#check Manin.hom_qga_sigma
#print axioms Manin.hom_qga_sigma
#check Manin.hom_qga_signed_pull
#print axioms Manin.hom_qga_signed_pull
#check Manin.hom_qga_snd
#print axioms Manin.hom_qga_snd
#check Manin.hom_qga_spec
#print axioms Manin.hom_qga_spec
#check Manin.hom_qga_spec_map
#print axioms Manin.hom_qga_spec_map
#check Manin.hom_qga_step
#print axioms Manin.hom_qga_step
#check Manin.hom_qga_subscheme
#print axioms Manin.hom_qga_subscheme
#check Manin.hom_qga_target
#print axioms Manin.hom_qga_target
#check Manin.hom_qga_test
#print axioms Manin.hom_qga_test
#check Manin.hom_qga_test_base
#print axioms Manin.hom_qga_test_base
#check Manin.hom_qga_trans_app
#print axioms Manin.hom_qga_trans_app
#check Manin.hom_qga_transport_val
#print axioms Manin.hom_qga_transport_val
#check Manin.hom_qga_twist_pull
#print axioms Manin.hom_qga_twist_pull
#check Manin.hom_qga_unique
#print axioms Manin.hom_qga_unique
#check Manin.hom_qga_universal
#print axioms Manin.hom_qga_universal
#check Manin.hom_qga_value
#print axioms Manin.hom_qga_value
#check Manin.hom_qga_value_app
#print axioms Manin.hom_qga_value_app
#check Manin.hom_qga_wedge
#print axioms Manin.hom_qga_wedge
#check Manin.hom_qgv_absolute
#print axioms Manin.hom_qgv_absolute
#check Manin.hom_qgv_adjust
#print axioms Manin.hom_qgv_adjust
#check Manin.hom_qgv_adjust_z
#print axioms Manin.hom_qgv_adjust_z
#check Manin.hom_qgv_base_u
#print axioms Manin.hom_qgv_base_u
#check Manin.hom_qgv_base_x
#print axioms Manin.hom_qgv_base_x
#check Manin.hom_qgv_bidegree
#print axioms Manin.hom_qgv_bidegree
#check Manin.hom_qgv_bijective_u
#print axioms Manin.hom_qgv_bijective_u
#check Manin.hom_qgv_bijective_x
#print axioms Manin.hom_qgv_bijective_x
#check Manin.hom_qgv_boundary
#print axioms Manin.hom_qgv_boundary
#check Manin.hom_qgv_bundle
#print axioms Manin.hom_qgv_bundle
#check Manin.hom_qgv_chart
#print axioms Manin.hom_qgv_chart
#check Manin.hom_qgv_class
#print axioms Manin.hom_qgv_class
#check Manin.hom_qgv_coeff
#print axioms Manin.hom_qgv_coeff
#check Manin.hom_qgv_comp_u
#print axioms Manin.hom_qgv_comp_u
#check Manin.hom_qgv_comp_x
#print axioms Manin.hom_qgv_comp_x
#check Manin.hom_qgv_continuous
#print axioms Manin.hom_qgv_continuous
#check Manin.hom_qgv_degree_twist
#print axioms Manin.hom_qgv_degree_twist
#check Manin.hom_qgv_degree_u
#print axioms Manin.hom_qgv_degree_u
#check Manin.hom_qgv_degree_x
#print axioms Manin.hom_qgv_degree_x
#check Manin.hom_qgv_descend
#print axioms Manin.hom_qgv_descend
#check Manin.hom_qgv_diagonal
#print axioms Manin.hom_qgv_diagonal
#check Manin.hom_qgv_end_u
#print axioms Manin.hom_qgv_end_u
#check Manin.hom_qgv_end_x
#print axioms Manin.hom_qgv_end_x
#check Manin.hom_qgv_equation
#print axioms Manin.hom_qgv_equation
#check Manin.hom_qgv_equivariant
#print axioms Manin.hom_qgv_equivariant
#check Manin.hom_qgv_exact
#print axioms Manin.hom_qgv_exact
#check Manin.hom_qgv_field_comp
#print axioms Manin.hom_qgv_field_comp
#check Manin.hom_qgv_field_id
#print axioms Manin.hom_qgv_field_id
#check Manin.hom_qgv_fixed
#print axioms Manin.hom_qgv_fixed
#check Manin.hom_qgv_frame
#print axioms Manin.hom_qgv_frame
#check Manin.hom_qgv_incl
#print axioms Manin.hom_qgv_incl
#check Manin.hom_qgv_injective
#print axioms Manin.hom_qgv_injective
#check Manin.hom_qgv_left
#print axioms Manin.hom_qgv_left
#check Manin.hom_qgv_lift_comp
#print axioms Manin.hom_qgv_lift_comp
#check Manin.hom_qgv_lift_id
#print axioms Manin.hom_qgv_lift_id
#check Manin.hom_qgv_local
#print axioms Manin.hom_qgv_local
#check Manin.hom_qgv_localize
#print axioms Manin.hom_qgv_localize
#check Manin.hom_qgv_monomial
#print axioms Manin.hom_qgv_monomial
#check Manin.hom_qgv_natural
#print axioms Manin.hom_qgv_natural
#check Manin.hom_qgv_open
#print axioms Manin.hom_qgv_open
#check Manin.hom_qgv_pair
#print axioms Manin.hom_qgv_pair
#check Manin.hom_qgv_product
#print axioms Manin.hom_qgv_product
#check Manin.hom_qgv_read_res
#print axioms Manin.hom_qgv_read_res
#check Manin.hom_qgv_read_u
#print axioms Manin.hom_qgv_read_u
#check Manin.hom_qgv_read_x
#print axioms Manin.hom_qgv_read_x
#check Manin.hom_qgv_realize_u
#print axioms Manin.hom_qgv_realize_u
#check Manin.hom_qgv_realize_x
#print axioms Manin.hom_qgv_realize_x
#check Manin.hom_qgv_res
#print axioms Manin.hom_qgv_res
#check Manin.hom_qgv_restriction
#print axioms Manin.hom_qgv_restriction
#check Manin.hom_qgv_right
#print axioms Manin.hom_qgv_right
#check Manin.hom_qgv_rulings
#print axioms Manin.hom_qgv_rulings
#check Manin.hom_qgv_scalar
#print axioms Manin.hom_qgv_scalar
#check Manin.hom_qgv_single
#print axioms Manin.hom_qgv_single
#check Manin.hom_qgv_transform
#print axioms Manin.hom_qgv_transform
#check Manin.hom_qgv_twist
#print axioms Manin.hom_qgv_twist
#check Manin.hom_qgv_unit
#print axioms Manin.hom_qgv_unit
#check Manin.hom_qgv_value
#print axioms Manin.hom_qgv_value
#check Manin.layerUc_both
#print axioms Manin.layerUc_both
#check Manin.layerUc_box
#print axioms Manin.layerUc_box
#check Manin.layerUc_coeff
#print axioms Manin.layerUc_coeff
#check Manin.layerUc_comparison
#print axioms Manin.layerUc_comparison
#check Manin.layerUc_cont_exp
#print axioms Manin.layerUc_cont_exp
#check Manin.layerUc_cont_fill
#print axioms Manin.layerUc_cont_fill
#check Manin.layerUc_cont_read
#print axioms Manin.layerUc_cont_read
#check Manin.layerUc_countable
#print axioms Manin.layerUc_countable
#check Manin.layerUc_det
#print axioms Manin.layerUc_det
#check Manin.layerUc_eval
#print axioms Manin.layerUc_eval
#check Manin.layerUc_eval_rat
#print axioms Manin.layerUc_eval_rat
#check Manin.layerUc_exceptions
#print axioms Manin.layerUc_exceptions
#check Manin.layerUc_exp
#print axioms Manin.layerUc_exp
#check Manin.layerUc_exp_jac
#print axioms Manin.layerUc_exp_jac
#check Manin.layerUc_exp_log
#print axioms Manin.layerUc_exp_log
#check Manin.layerUc_exp_transport
#print axioms Manin.layerUc_exp_transport
#check Manin.layerUc_exp_val
#print axioms Manin.layerUc_exp_val
#check Manin.layerUc_factorial
#print axioms Manin.layerUc_factorial
#check Manin.layerUc_fill
#print axioms Manin.layerUc_fill
#check Manin.layerUc_fill_diff
#print axioms Manin.layerUc_fill_diff
#check Manin.layerUc_good
#print axioms Manin.layerUc_good
#check Manin.layerUc_groupCountable
#print axioms Manin.layerUc_groupCountable
#check Manin.layerUc_haar
#print axioms Manin.layerUc_haar
#check Manin.layerUc_jac
#print axioms Manin.layerUc_jac
#check Manin.layerUc_jacobians
#print axioms Manin.layerUc_jacobians
#check Manin.layerUc_lattice
#print axioms Manin.layerUc_lattice
#check Manin.layerUc_left
#print axioms Manin.layerUc_left
#check Manin.layerUc_left_jac
#print axioms Manin.layerUc_left_jac
#check Manin.layerUc_lie_read
#print axioms Manin.layerUc_lie_read
#check Manin.layerUc_log
#print axioms Manin.layerUc_log
#check Manin.layerUc_log_exp
#print axioms Manin.layerUc_log_exp
#check Manin.layerUc_log_jac
#print axioms Manin.layerUc_log_jac
#check Manin.layerUc_log_transport
#print axioms Manin.layerUc_log_transport
#check Manin.layerUc_log_val
#print axioms Manin.layerUc_log_val
#check Manin.layerUc_mass
#print axioms Manin.layerUc_mass
#check Manin.layerUc_normalized
#print axioms Manin.layerUc_normalized
#check Manin.layerUc_preserving
#print axioms Manin.layerUc_preserving
#check Manin.layerUc_reciprocal
#print axioms Manin.layerUc_reciprocal
#check Manin.layerUc_right
#print axioms Manin.layerUc_right
#check Manin.layerUc_right_jac
#print axioms Manin.layerUc_right_jac
#check Manin.layerUc_shift_exp
#print axioms Manin.layerUc_shift_exp
#check Manin.layerUc_shift_pow
#print axioms Manin.layerUc_shift_pow
#check Manin.layerUc_sigma
#print axioms Manin.layerUc_sigma
#check Manin.layerUc_step
#print axioms Manin.layerUc_step
#check Manin.layerUc_translate
#print axioms Manin.layerUc_translate
#check Manin.layerUc_transport
#print axioms Manin.layerUc_transport
#check Manin.layerUc_tri
#print axioms Manin.layerUc_tri
#check Manin.layerUc_unique
#print axioms Manin.layerUc_unique
#check Manin.layerUtTraceFourier_box
#print axioms Manin.layerUtTraceFourier_box
#check Manin.layerUtTraceFourier_dual
#print axioms Manin.layerUtTraceFourier_dual
#check Manin.layerUtTraceFourier_indicator
#print axioms Manin.layerUtTraceFourier_indicator
#check Manin.layerUtTraceFourier_inversion
#print axioms Manin.layerUtTraceFourier_inversion
#check Manin.layerUtTraceHaar_isAddHaar
#print axioms Manin.layerUtTraceHaar_isAddHaar
#check Manin.layerUtTraceHaar_mass
#print axioms Manin.layerUtTraceHaar_mass
#check Manin.layerUtTraceHaar_reciprocal
#print axioms Manin.layerUtTraceHaar_reciprocal
#check Manin.layerUtTraceNorm_good
#print axioms Manin.layerUtTraceNorm_good
#check Manin.layerUtTraceNorm_ne_zero
#print axioms Manin.layerUtTraceNorm_ne_zero
#check Manin.layerUtTraceNorm_pow
#print axioms Manin.layerUtTraceNorm_pow
#check Manin.layerUtTraceScale_good
#print axioms Manin.layerUtTraceScale_good
#check Manin.layerUtTraceScale_ne_top
#print axioms Manin.layerUtTraceScale_ne_top
#check Manin.layerUtTraceScale_ne_zero
#print axioms Manin.layerUtTraceScale_ne_zero
#check Manin.layerUtTraceScale_normalization
#print axioms Manin.layerUtTraceScale_normalization
#check Manin.layerUtTrace_annihilator
#print axioms Manin.layerUtTrace_annihilator
#check Manin.layerUtTrace_annihilator_dual
#print axioms Manin.layerUtTrace_annihilator_dual
#check Manin.layerUtTrace_codifferent
#print axioms Manin.layerUtTrace_codifferent
#check Manin.layerUtTrace_compact
#print axioms Manin.layerUtTrace_compact
#check Manin.layerUtTrace_different_pow
#print axioms Manin.layerUtTrace_different_pow
#check Manin.layerUtTrace_dual_mass
#print axioms Manin.layerUtTrace_dual_mass
#check Manin.layerUtTrace_dual_open
#print axioms Manin.layerUtTrace_dual_open
#check Manin.layerUtTrace_locallyCompact
#print axioms Manin.layerUtTrace_locallyCompact
#check Manin.layerUtTrace_open
#print axioms Manin.layerUtTrace_open
#check Manin.homQacMatrix
#print axioms Manin.homQacMatrix
#check Manin.hom_qac_adele_continuous
#print axioms Manin.hom_qac_adele_continuous
#check Manin.hom_qac_adele_symm_continuous
#print axioms Manin.hom_qac_adele_symm_continuous
#check Manin.hom_qac_apply
#print axioms Manin.hom_qac_apply
#check Manin.hom_qac_box
#print axioms Manin.hom_qac_box
#check Manin.hom_qac_box_compact
#print axioms Manin.hom_qac_box_compact
#check Manin.hom_qac_box_open
#print axioms Manin.hom_qac_box_open
#check Manin.hom_qac_chart
#print axioms Manin.hom_qac_chart
#check Manin.hom_qac_cofinite
#print axioms Manin.hom_qac_cofinite
#check Manin.hom_qac_component
#print axioms Manin.hom_qac_component
#check Manin.hom_qac_components
#print axioms Manin.hom_qac_components
#check Manin.hom_qac_cont_entry
#print axioms Manin.hom_qac_cont_entry
#check Manin.hom_qac_cont_poly
#print axioms Manin.hom_qac_cont_poly
#check Manin.hom_qac_coord
#print axioms Manin.hom_qac_coord
#check Manin.hom_qac_cover
#print axioms Manin.hom_qac_cover
#check Manin.hom_qac_det
#print axioms Manin.hom_qac_det
#check Manin.hom_qac_diagonal
#print axioms Manin.hom_qac_diagonal
#check Manin.hom_qac_entry
#print axioms Manin.hom_qac_entry
#check Manin.hom_qac_eval
#print axioms Manin.hom_qac_eval
#check Manin.hom_qac_exists
#print axioms Manin.hom_qac_exists
#check Manin.hom_qac_extend
#print axioms Manin.hom_qac_extend
#check Manin.hom_qac_extend_continuous
#print axioms Manin.hom_qac_extend_continuous
#check Manin.hom_qac_extend_symm
#print axioms Manin.hom_qac_extend_symm
#check Manin.hom_qac_factor
#print axioms Manin.hom_qac_factor
#check Manin.hom_qac_family
#print axioms Manin.hom_qac_family
#check Manin.hom_qac_frame
#print axioms Manin.hom_qac_frame
#check Manin.hom_qac_glue
#print axioms Manin.hom_qac_glue
#check Manin.hom_qac_height
#print axioms Manin.hom_qac_height
#check Manin.hom_qac_inducing
#print axioms Manin.hom_qac_inducing
#check Manin.hom_qac_integral
#print axioms Manin.hom_qac_integral
#check Manin.hom_qac_inverse
#print axioms Manin.hom_qac_inverse
#check Manin.hom_qac_lift
#print axioms Manin.hom_qac_lift
#check Manin.hom_qac_local
#print axioms Manin.hom_qac_local
#check Manin.hom_qac_membership
#print axioms Manin.hom_qac_membership
#check Manin.hom_qac_n
#print axioms Manin.hom_qac_n
#check Manin.hom_qac_n_continuous
#print axioms Manin.hom_qac_n_continuous
#check Manin.hom_qac_norm_continuous
#print axioms Manin.hom_qac_norm_continuous
#check Manin.hom_qac_number_field
#print axioms Manin.hom_qac_number_field
#check Manin.hom_qac_open
#print axioms Manin.hom_qac_open
#check Manin.hom_qac_pair
#print axioms Manin.hom_qac_pair
#check Manin.hom_qac_patch_open
#print axioms Manin.hom_qac_patch_open
#check Manin.hom_qac_place
#print axioms Manin.hom_qac_place
#check Manin.hom_qac_product
#print axioms Manin.hom_qac_product
#check Manin.hom_qac_product_continuous
#print axioms Manin.hom_qac_product_continuous
#check Manin.hom_qac_product_eq
#print axioms Manin.hom_qac_product_eq
#check Manin.hom_qac_rational
#print axioms Manin.hom_qac_rational
#check Manin.hom_qac_regular
#print axioms Manin.hom_qac_regular
#check Manin.hom_qac_representative_continuous
#print axioms Manin.hom_qac_representative_continuous
#check Manin.hom_qac_rows
#print axioms Manin.hom_qac_rows
#check Manin.hom_qac_section_chart
#print axioms Manin.hom_qac_section_chart
#check Manin.hom_qac_section_continuous
#print axioms Manin.hom_qac_section_continuous
#check Manin.hom_qac_sigma
#print axioms Manin.hom_qac_sigma
#check Manin.hom_qac_stage_adele
#print axioms Manin.hom_qac_stage_adele
#check Manin.hom_qac_symm_apply
#print axioms Manin.hom_qac_symm_apply
#check Manin.hom_qac_transport
#print axioms Manin.hom_qac_transport
#check Manin.hom_qac_unit
#print axioms Manin.hom_qac_unit
#check Manin.hom_qac_xpt
#print axioms Manin.hom_qac_xpt
