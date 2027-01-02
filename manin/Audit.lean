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
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Manin).isPrefixOf m then
      roots := roots ++ md.constNames
      for ci in md.constants do
        if let .thmInfo info := ci then
          let n := info.name
          if !isPrivateName n && !env.isProjectionFn n && (← findDeclarationRangesCore? n).isSome then
            thms := thms.push n.toString
  let mut expected : Array String := #[]
  for line in (← IO.FS.readFile "Dependencies.tsv").splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols[2]? == some "checked" then expected := expected.push cols[4]!
  let extra := thms.filter fun n => !expected.contains n
  let missing := expected.filter fun n => !thms.contains n
  unless extra.isEmpty && missing.isEmpty do
    throwError "Unexpected theorem names {extra}, missing registered proofs {missing}"
  logInfo m!"Matched {thms.size} public theorem names to the register"
  if roots.isEmpty then throwError "No Manin declarations found"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  -- More than one module can emit the same generated equation.
  let unique := roots.foldl (fun (ns : NameSet) n => ns.insert n) {}
  logInfo m!"Audited {unique.toList.length} distinct declarations in {roots.size} module entries. Axioms {s.axioms}"

/- Check direct references between registered theorem types and proof terms.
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
      let .thmInfo info := ci | continue
      let some src := ids[info.name.toString]? | continue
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
      for dep in info.value.getUsedConstants ++ info.type.getUsedConstants do
        let some dst := ids[dep.toString]? | continue
        if counted.contains dst then continue
        counted := counted.insert dst
        links := links + 1
        unless seen.contains dst do
          throwError "Outside dependency plan: {info.name} ({src}) uses {dep} ({dst})"
  unless sources == ids.size && sources > 0 do
    throwError "Found {sources} theorem sources for {ids.size} registered proofs"
  logInfo m!"Checked {links} direct references among {sources} theorems against the dependency plan"

#check Manin.isCompact_dualSlice
#check Manin.count_asymptotic_of_formula5
#check Manin.formula5_of_truncation
#check Manin.count_asymptotic_of_truncation
#print axioms Manin.count_asymptotic_of_truncation
#print axioms Manin.isCompact_dualSlice
#check Manin.formula5_of_intervalTests_and_boxes
#check Manin.count_asymptotic_of_intervalTests_and_boxes
#print axioms Manin.count_asymptotic_of_intervalTests_and_boxes
#check Manin.formula5_of_comparison
#check Manin.count_and_closure_of_formula5
#print axioms Manin.count_and_closure_of_formula5
#check Manin.jointLimit_of_chart
#print axioms Manin.jointLimit_of_chart
#check Manin.sectionFour_of_localizedMeasures
#print axioms Manin.sectionFour_of_localizedMeasures
#check Manin.count_upper_of_smoothing
#check Manin.sectionFour_of_vagueProducts
#print axioms Manin.sectionFour_of_vagueProducts
#check Manin.vagueProducts_of_translated
#print axioms Manin.vagueProducts_of_translated
#check Manin.sectionFour_of_translated
#check Manin.sectionFour_of_translated_and_smoothing
#print axioms Manin.sectionFour_of_translated_and_smoothing
#check Manin.sectionFour_of_generators
#print axioms Manin.sectionFour_of_generators
#check Manin.translatedAlong_of_family
#check Manin.formula4Along_of_translated
#check Manin.moving_and_compact_of_comparison
#check Manin.commonLimits_of_comparison
#print Manin.CommonLimits
#print axioms Manin.moving_and_compact_of_comparison
#print axioms Manin.commonLimits_of_comparison
#check Manin.tendsto_jointSum
#check Manin.translatedAlong_of_metricShift
#check Manin.commonLimits_of_shiftedComparison
#check Manin.movingFormula4_of_shiftedComparison
#print Manin.MetricShift
#print axioms Manin.commonLimits_of_shiftedComparison
#print axioms Manin.movingFormula4_of_shiftedComparison
#check Manin.sum_integral_brauer_box
#check Manin.meanLimit_of_untwisted
#check Manin.commonLimits_of_adelicComparison
#check Manin.movingFormula4_of_adelicComparison
#print axioms Manin.commonLimits_of_adelicComparison
#print axioms Manin.movingFormula4_of_adelicComparison
#check Manin.integral_groupWeight
#check Manin.upper_of_groupVolume
#check Manin.upper_of_groupBoundary
#check Manin.exists_rightLevel_bump
#check Manin.commonLimits_of_periodComparison
#print axioms Manin.integral_groupWeight
#print axioms Manin.upper_of_groupBoundary
#print axioms Manin.commonLimits_of_periodComparison
#check Manin.map_inverseHeightMeasure
#check Manin.integral_limitSlice
#check Manin.sliceConvergence_of_tripleTests
#check Manin.vagueSlice_of_translated
#print Manin.SliceConvergence
#print axioms Manin.vagueSlice_of_translated
#check Manin.tendsto_ideal_series
#check Manin.tendsto_ray_series_of_power_saving
#check Manin.tendsto_hecke_series
#check Manin.uniform_place_bound
#check Manin.exceptional_place_bound
#print axioms Manin.tendsto_ray_series_of_power_saving
#print axioms Manin.tendsto_hecke_series
#print axioms Manin.uniform_place_bound
#print axioms Manin.exceptional_place_bound
#check Manin.uniform_place_boxes
#print axioms Manin.uniform_place_boxes
#check Manin.tendsto_coprime_series
#check Manin.tendsto_numberField_series
#print Manin.RayClassEstimate
#print axioms Manin.tendsto_coprime_series
#print axioms Manin.tendsto_numberField_series
#check Manin.ideal_totient_ratio
#check Manin.tendsto_deleted_prime_series
#print axioms Manin.tendsto_deleted_prime_series
#check Manin.regularizedLimit_of_prime_contacts
#print axioms Manin.regularizedLimit_of_prime_contacts
#check Manin.corrected_mass
#print axioms Manin.corrected_mass
#check Manin.partitionVariationLE_limit
#print axioms Manin.partitionVariationLE_limit
#check Manin.partitionVariationLE_error
#print axioms Manin.partitionVariationLE_error
#check Manin.regularProduct_perm
#print axioms Manin.regularProduct_perm
#check Manin.regularProduct_cancel_localInverse
#print axioms Manin.regularProduct_cancel_localInverse
#check Manin.atomicInverse_apply
#print axioms Manin.atomicInverse_apply
#check Manin.respectsLowerSets_of_tendsto
#print axioms Manin.respectsLowerSets_of_tendsto
#print Manin.RegularizedLimit
#print Manin.PartitionVariationLE
#print Manin.KernelMeasure
#check Manin.kernelMeasure_orthant_of_uniformSetLimit
#print axioms Manin.kernelMeasure_orthant_of_uniformSetLimit
#check Manin.eventually_ideal_sum_stable
#print axioms Manin.eventually_ideal_sum_stable
#check Manin.tendsto_corrected_action
#print axioms Manin.tendsto_corrected_action
#check Manin.translated_limit_of_exhaustion
#print axioms Manin.translated_limit_of_exhaustion
#check Manin.exists_tensor_limit
#print axioms Manin.exists_tensor_limit
#check Manin.regularProduct_localInverse_expansion
#print axioms Manin.regularProduct_localInverse_expansion
#check Manin.eventually_inverse_eq_ideal
#print axioms Manin.eventually_inverse_eq_ideal
#check Manin.volumeBoxBound_of_majorants
#print axioms Manin.volumeBoxBound_of_majorants
#check Manin.translatedMajorants_of_cylinders
#print axioms Manin.translatedMajorants_of_cylinders
#check Manin.translated_twist_of_cylinders
#print axioms Manin.translated_twist_of_cylinders
#check Manin.goodFactors_of_contacts
#print axioms Manin.goodFactors_of_contacts
#check Manin.finiteVolumeLimit_of_euler
#print axioms Manin.finiteVolumeLimit_of_euler
#print Manin.CylinderFormula
#print Manin.EulerIndexing
#print Manin.GoodFactors
#print Manin.FiniteVolumeLimit
#check Manin.eulerIndexing_of_finsupp
#print axioms Manin.eulerIndexing_of_finsupp
#check Manin.volumeBoxBound_of_cylinders
#print axioms Manin.volumeBoxBound_of_cylinders
#check Manin.twisted_limit_of_cylinders
#print axioms Manin.twisted_limit_of_cylinders
#check Manin.existsUnique_restricted_ambient
#print axioms Manin.existsUnique_restricted_ambient
#check Manin.restrictedMeasure_marginal
#print axioms Manin.restrictedMeasure_marginal
#check Manin.restrictedMeasure_cylinderFormula
#print axioms Manin.restrictedMeasure_cylinderFormula
#check Manin.volumeBoxBound_restricted
#print axioms Manin.volumeBoxBound_restricted
#check Manin.twisted_limit_restricted
#print axioms Manin.twisted_limit_restricted
#check Manin.prod_idealExponentEquiv
#print axioms Manin.prod_idealExponentEquiv
#check Manin.finiteVolumeLimit_of_contacts
#print axioms Manin.finiteVolumeLimit_of_contacts
#print Manin.ContactSeries
#print Manin.restrictedMeasure
#check Manin.log_idealNorm_eq_sum
#print axioms Manin.log_idealNorm_eq_sum
#check Manin.idealWeight_eq_prod
#print axioms Manin.idealWeight_eq_prod
#check Manin.volumeBoxBound_of_contacts
#print axioms Manin.volumeBoxBound_of_contacts
#check Manin.twisted_volume_of_contacts
#print axioms Manin.twisted_volume_of_contacts
#print Manin.ValidRow
#print Manin.LocalEstimate
#print Manin.firstContact
#check Manin.exists_primeListing
#print axioms Manin.exists_primeListing
#check Manin.dvd_primeModulus_iff
#print axioms Manin.dvd_primeModulus_iff
#check Manin.primeIndexEquiv_absNorm
#print axioms Manin.primeIndexEquiv_absNorm
#check Manin.eulerCoordinate_of_rayClassEstimate
#print axioms Manin.eulerCoordinate_of_rayClassEstimate
#check Manin.eulerCoordinate_hecke
#print axioms Manin.eulerCoordinate_hecke
#check Manin.validRow_arithmetic
#print axioms Manin.validRow_arithmetic
#check Manin.contactSeries_of_localEstimate
#print axioms Manin.contactSeries_of_localEstimate
#check Manin.volumeBoxBound_of_rows
#print axioms Manin.volumeBoxBound_of_rows
#check Manin.twisted_volume_of_rows
#print axioms Manin.twisted_volume_of_rows
#check Manin.validRow_of_primeSupport
#print axioms Manin.validRow_of_primeSupport
#check Manin.rayResidue_primeModulus_complex
#print axioms Manin.rayResidue_primeModulus_complex
#check Manin.boxMeasure_eq_of_compact_tests
#print axioms Manin.boxMeasure_eq_of_compact_tests
#print Manin.RowExpansion
#print Manin.BorelExpansion
#print Manin.FieldCountInput
#print Manin.SimplePoleTauberian
#print Manin.IdealContinuations
#print Manin.TateComparison
#print Manin.TwistInput
#print Manin.TwistBounds
#check Manin.tendsto_degreeOne_count
#print axioms Manin.tendsto_degreeOne_count
#check Manin.rayResidue_largerModulus_complex
#print axioms Manin.rayResidue_largerModulus_complex
#check Manin.hasProd_mass_of_contacts
#print axioms Manin.hasProd_mass_of_contacts
#check Manin.kernelMeasure_of_limit
#print axioms Manin.kernelMeasure_of_limit
#check Manin.borelExpansion_of_fields
#print axioms Manin.borelExpansion_of_fields
#check Manin.volumeBoxBound_of_fields
#print axioms Manin.volumeBoxBound_of_fields
#check Manin.twisted_volume_of_fields
#print axioms Manin.twisted_volume_of_fields
#check Manin.twisted_volume_of_fields_zero
#print axioms Manin.twisted_volume_of_fields_zero
#check Manin.hasSum_heckeCoeff
#print axioms Manin.hasSum_heckeCoeff
#check Manin.hecke_cancellation_of_tate
#print axioms Manin.hecke_cancellation_of_tate
#check Manin.twistInput_of_tate
#print axioms Manin.twistInput_of_tate

#print Manin.OrderFormulas
#print Manin.ExceptionalCover
#print Manin.ResidueCount
#print Manin.BranchLifts
#print Manin.ReductionFibers
#print Manin.BranchSums
#print Manin.BoundaryVolumeLimit
#check Manin.relativePrime_equal_norm_iff
#print axioms Manin.relativePrime_equal_norm_iff
#check Manin.order_ratio_of_determinant_errors
#print axioms Manin.order_ratio_of_determinant_errors
#check Manin.phase_integral_of_branchLifts
#print axioms Manin.phase_integral_of_branchLifts
#check Manin.localEstimates_of_goodReduction
#print axioms Manin.localEstimates_of_goodReduction
#check Manin.boundaryVolumeLimit_of_products
#print axioms Manin.boundaryVolumeLimit_of_products
#check Manin.untwistedLimit_of_boundary
#print axioms Manin.untwistedLimit_of_boundary
#check Manin.volumeBoxBound_transport
#print axioms Manin.volumeBoxBound_transport
#check Manin.tendsto_volume_transport
#print axioms Manin.tendsto_volume_transport
#check Manin.norm_open_count_error
#print axioms Manin.norm_open_count_error
#check Manin.pairedEstimates_of_goodReduction
#print axioms Manin.pairedEstimates_of_goodReduction
#check Manin.normalizedFactor_eq_artin
#print axioms Manin.normalizedFactor_eq_artin
#check Manin.artin_main_term
#print axioms Manin.artin_main_term

#print Manin.PlaceData
#print Manin.ProductFactors
#print Manin.ProductModel
#check Manin.unramified_volume_of_fields
#print axioms Manin.unramified_volume_of_fields
#check Manin.tendsto_field_zero_of_purity
#print axioms Manin.tendsto_field_zero_of_purity
#check Manin.localInputs_of_placeData
#print axioms Manin.localInputs_of_placeData
#check Manin.volume_of_productModel
#print axioms Manin.volume_of_productModel
#check Manin.adelicVolume_of_productModels
#print axioms Manin.adelicVolume_of_productModels
#check Manin.volumeInputs_of_productModels
#print axioms Manin.volumeInputs_of_productModels
#check Manin.uniform_deletion_tail_of_inv_sq
#print axioms Manin.uniform_deletion_tail_of_inv_sq
#check Manin.uniform_nonintegral_mass
#print axioms Manin.uniform_nonintegral_mass
#check Manin.peyre_test_integral
#print axioms Manin.peyre_test_integral
#check Manin.exists_peyre_mass_of_artin
#print axioms Manin.exists_peyre_mass_of_artin
#check Manin.productFactors_of_peyre
#print axioms Manin.productFactors_of_peyre
#check Manin.volume_of_peyre_models
#print axioms Manin.volume_of_peyre_models

#print Manin.LayerBCH
#print Manin.LocalLayer
#check Manin.additive_map_of_layer
#print axioms Manin.additive_map_of_layer
#check Manin.first_layer_contraction
#print axioms Manin.first_layer_contraction
#check Manin.layer_commutator
#print axioms Manin.layer_commutator
#check Manin.cofinite_localLayer
#print axioms Manin.cofinite_localLayer
#check Manin.cofinite_higher_contraction
#print axioms Manin.cofinite_higher_contraction
#check Manin.integrable_unitary_orbit
#print axioms Manin.integrable_unitary_orbit
#check Manin.central_phase_on_translated_average
#print axioms Manin.central_phase_on_translated_average
#check Manin.higher_slice_contraction
#print axioms Manin.higher_slice_contraction
#check Manin.integral_prod_weighted_slice_replace
#print axioms Manin.integral_prod_weighted_slice_replace
#check Manin.sliceProduct_bounds
#print axioms Manin.sliceProduct_bounds
#check Manin.integral_slice_independent
#print axioms Manin.integral_slice_independent
#check Manin.exists_slice_product_lt
#print axioms Manin.exists_slice_product_lt
#check Manin.slice_vanishing
#print axioms Manin.slice_vanishing
#print Manin.CylinderInduction
#print Manin.LowerStageTests
#check Manin.exists_slice_cylinder_partition
#print axioms Manin.exists_slice_cylinder_partition
#check Manin.cylinderInduction_of_lower_stage
#print axioms Manin.cylinderInduction_of_lower_stage
#print Manin.BCHExpansion
#check Manin.layerBCH_of_expansion
#print axioms Manin.layerBCH_of_expansion
#check Manin.log_additive_mod_derived_of_expansion
#print axioms Manin.log_additive_mod_derived_of_expansion
#check Manin.tendsto_mass_of_lower_stage
#print axioms Manin.tendsto_mass_of_lower_stage
#check Manin.slice_vanishing_of_lower_stage
#print axioms Manin.slice_vanishing_of_lower_stage

#print Manin.ScalarStageTests
#print Manin.SliceSplit
#print Manin.PhaseSlices
#check Manin.slice_orbit_independent
#print axioms Manin.slice_orbit_independent
#check Manin.exists_slice_operators
#print axioms Manin.exists_slice_operators
#check Manin.slice_action_step
#print axioms Manin.slice_action_step
#check Manin.slice_eval_of_action
#print axioms Manin.slice_eval_of_action
#check Manin.integral_sliceProduct
#print axioms Manin.integral_sliceProduct
#check Manin.slice_phase_limit
#print axioms Manin.slice_phase_limit
#check Manin.lower_stage_of_scalar
#print axioms Manin.lower_stage_of_scalar
#check Manin.lower_stage_all_continuous
#print axioms Manin.lower_stage_all_continuous
#check Manin.averaging_of_stage_induction
#print axioms Manin.averaging_of_stage_induction
#check Manin.phase_limit_of_slices
#print axioms Manin.phase_limit_of_slices
#check Manin.averaging_of_phase_slices
#print axioms Manin.averaging_of_phase_slices

#check Manin.slice_density_integral
#print axioms Manin.slice_density_integral

#check Manin.narrowRel_refl
#print axioms Manin.narrowRel_refl
#check Manin.narrowRel_symm
#print axioms Manin.narrowRel_symm
#check Manin.narrowRel_iff_normalized
#print axioms Manin.narrowRel_iff_normalized
#check Manin.narrowRel_trans
#print axioms Manin.narrowRel_trans
#check Manin.narrowRel_mul
#print axioms Manin.narrowRel_mul
#check Manin.narrowClass_eq_iff
#print axioms Manin.narrowClass_eq_iff
#check Manin.narrowClass_surjective
#print axioms Manin.narrowClass_surjective
#check Manin.narrowClass_multiplicative
#print axioms Manin.narrowClass_multiplicative
#check Manin.narrowClass_finite
#print axioms Manin.narrowClass_finite
#check Manin.narrow_residue_limit
#print axioms Manin.narrow_residue_limit
#check Manin.narrow_estimate
#print axioms Manin.narrow_estimate
#check Manin.narrow_field_input
#print axioms Manin.narrow_field_input
#check Manin.narrow_field_count
#print axioms Manin.narrow_field_count
#check Manin.narrow_character_mean
#print axioms Manin.narrow_character_mean
#check Manin.narrow_deleted_series
#print axioms Manin.narrow_deleted_series
#check Manin.narrowClass_eq_iff_fraction
#print axioms Manin.narrowClass_eq_iff_fraction
#check Manin.narrowPrincipal_local
#print axioms Manin.narrowPrincipal_local
#check Manin.narrowLocal_principal
#print axioms Manin.narrowLocal_principal
#check Manin.narrowClass_eq_iff_local
#print axioms Manin.narrowClass_eq_iff_local
#check Manin.narrowFraction_eq_iff
#print axioms Manin.narrowFraction_eq_iff
#check Manin.narrowFraction_representative
#print axioms Manin.narrowFraction_representative
#check Manin.narrow_window
#print axioms Manin.narrow_window
#check Manin.narrowFraction_denominator
#print axioms Manin.narrowFraction_denominator
#check Manin.narrowFraction_integral
#print axioms Manin.narrowFraction_integral
#check Manin.narrow_uniformizer_exists
#print axioms Manin.narrow_uniformizer_exists
#check Manin.narrow_descent
#print axioms Manin.narrow_descent
#check Manin.narrow_idele_mean
#print axioms Manin.narrow_idele_mean
#check Manin.narrowLocalUnits_of_dvd
#print axioms Manin.narrowLocalUnits_of_dvd
#check Manin.narrow_conductor_limits
#print axioms Manin.narrow_conductor_limits
#check Manin.narrowSingleAdele_mul
#print axioms Manin.narrowSingleAdele_mul
#check Manin.narrow_infinite_trivial
#print axioms Manin.narrow_infinite_trivial
#check Manin.narrow_adic_tendsto
#print axioms Manin.narrow_adic_tendsto
#check Manin.narrow_idele_tendsto
#print axioms Manin.narrow_idele_tendsto
#check Manin.narrow_conductor_exists
#print axioms Manin.narrow_conductor_exists
#check Manin.narrow_finite_descent
#print axioms Manin.narrow_finite_descent
#check Manin.narrow_finite_limits
#print axioms Manin.narrow_finite_limits
#check Manin.narrowOne_split
#print axioms Manin.narrowOne_split
#check Manin.narrowOne_class_eq
#print axioms Manin.narrowOne_class_eq
#check Manin.narrowOne_residue_limit
#print axioms Manin.narrowOne_residue_limit
#check Manin.narrowOne_residue
#print axioms Manin.narrowOne_residue
#check Manin.narrowOne_pullback
#print axioms Manin.narrowOne_pullback
#check Manin.narrowOne_character_mean
#print axioms Manin.narrowOne_character_mean
#check Manin.narrowOne_finite_limits
#print axioms Manin.narrowOne_finite_limits
#check Manin.narrow_finite_limits_all
#print axioms Manin.narrow_finite_limits_all
#check Manin.unitaryArch_finite
#print axioms Manin.unitaryArch_finite
#check Manin.unitaryArchNorm_mul
#print axioms Manin.unitaryArchNorm_mul
#check Manin.unitaryArchNorm_pos
#print axioms Manin.unitaryArchNorm_pos
#check Manin.unitaryArchNorm_arch
#print axioms Manin.unitaryArchNorm_arch
#check Manin.unitaryFiniteNorm_pos
#print axioms Manin.unitaryFiniteNorm_pos
#check Manin.unitaryFiniteNorm_mul
#print axioms Manin.unitaryFiniteNorm_mul
#check Manin.unitaryFiniteNorm_one
#print axioms Manin.unitaryFiniteNorm_one
#check Manin.unitaryFiniteNorm_uniformizer
#print axioms Manin.unitaryFiniteNorm_uniformizer
#check Manin.unitaryFiniteNorm_principal
#print axioms Manin.unitaryFiniteNorm_principal
#check Manin.unitaryIdealIdele_multiplicative
#print axioms Manin.unitaryIdealIdele_multiplicative
#check Manin.unitaryIdealIdele_prime
#print axioms Manin.unitaryIdealIdele_prime
#check Manin.unitary_weight
#print axioms Manin.unitary_weight
#check Manin.unitary_weight_multiplicative
#print axioms Manin.unitary_weight_multiplicative
#check Manin.unitary_weight_norm
#print axioms Manin.unitary_weight_norm
#check Manin.unitary_weight_prime
#print axioms Manin.unitary_weight_prime
#check Manin.unitary_weight_conj
#print axioms Manin.unitary_weight_conj
#check Manin.unitaryNorm_pos
#print axioms Manin.unitaryNorm_pos
#check Manin.unitaryNorm_mul
#print axioms Manin.unitaryNorm_mul
#check Manin.unitaryNorm_arch
#print axioms Manin.unitaryNorm_arch
#check Manin.unitaryNorm_principal
#print axioms Manin.unitaryNorm_principal
#check Manin.unitaryNorm_uniformizer
#print axioms Manin.unitaryNorm_uniformizer
#check Manin.unitaryNorm_ideal
#print axioms Manin.unitaryNorm_ideal
#check Manin.unitary_conj_character
#print axioms Manin.unitary_conj_character
#check Manin.unitary_tate_term
#print axioms Manin.unitary_tate_term
#check Manin.unitary_tate_comparison
#print axioms Manin.unitary_tate_comparison
#check Manin.unitary_cancellation_of_tate
#print axioms Manin.unitary_cancellation_of_tate
#check Manin.unitary_cancellation
#print axioms Manin.unitary_cancellation
#check Manin.unitary_omitted_limits
#print axioms Manin.unitary_omitted_limits
#check Manin.unitary_delete
#print axioms Manin.unitary_delete
#check Manin.unitary_pole_mul
#print axioms Manin.unitary_pole_mul
#check Manin.unitaryExtra_mem
#print axioms Manin.unitaryExtra_mem
#check Manin.unitaryRestrict_sum
#print axioms Manin.unitaryRestrict_sum
#check Manin.unitary_one_nested
#print axioms Manin.unitary_one_nested
#check Manin.unitary_norm_term_mul
#print axioms Manin.unitary_norm_term_mul
#check Manin.unitaryZetaFactor_diff
#print axioms Manin.unitaryZetaFactor_diff
#check Manin.unitaryZetaFactor_residue
#print axioms Manin.unitaryZetaFactor_residue
#check Manin.unitary_zeta_delete
#print axioms Manin.unitary_zeta_delete
#check Manin.unitary_deleted_zeta
#print axioms Manin.unitary_deleted_zeta
#check Manin.unitaryZetaFactor_one
#print axioms Manin.unitaryZetaFactor_one
#check Manin.unitaryZetaFactor_pow
#print axioms Manin.unitaryZetaFactor_pow
#check Manin.unitary_omitted_full
#print axioms Manin.unitary_omitted_full
#check Manin.unitaryRestrict_val
#print axioms Manin.unitaryRestrict_val
#check Manin.unitaryFiniteNorm_continuous
#print axioms Manin.unitaryFiniteNorm_continuous
#check Manin.unitaryArchNorm_continuous
#print axioms Manin.unitaryArchNorm_continuous
#check Manin.unitaryArch_continuous
#print axioms Manin.unitaryArch_continuous
#check Manin.unitaryNorm_continuous
#print axioms Manin.unitaryNorm_continuous
#check Manin.unitaryClassNorm_mk
#print axioms Manin.unitaryClassNorm_mk
#check Manin.unitaryClassNorm_pos
#print axioms Manin.unitaryClassNorm_pos
#check Manin.unitaryClassNorm_continuous
#print axioms Manin.unitaryClassNorm_continuous
#check Manin.unitaryClass_character
#print axioms Manin.unitaryClass_character
#check Manin.unitary_reflect_diff
#print axioms Manin.unitary_reflect_diff
#check Manin.unitary_reflect_term
#print axioms Manin.unitary_reflect_term
#check Manin.unitary_reflect_tate
#print axioms Manin.unitary_reflect_tate
#check Manin.unitary_single_cancellation
#print axioms Manin.unitary_single_cancellation
#check Manin.unitary_omitted_single
#print axioms Manin.unitary_omitted_single
#check Manin.unitary_nested_unramified
#print axioms Manin.unitary_nested_unramified
#check Manin.unitary_nested_weight
#print axioms Manin.unitary_nested_weight
#check Manin.unitaryEuler_diff
#print axioms Manin.unitaryEuler_diff
#check Manin.unitaryEuler_ne
#print axioms Manin.unitaryEuler_ne
#check Manin.unitary_series_sum
#print axioms Manin.unitary_series_sum
#check Manin.unitary_series_delete
#print axioms Manin.unitary_series_delete
#check Manin.unitary_series_restore
#print axioms Manin.unitary_series_restore
#check Manin.unitary_tate_iff_on
#print axioms Manin.unitary_tate_iff_on
#check Manin.unitary_comparison_delete
#print axioms Manin.unitary_comparison_delete
#check Manin.unitary_comparison_restore
#print axioms Manin.unitary_comparison_restore
#check Manin.unitary_nested_tate_iff
#print axioms Manin.unitary_nested_tate_iff
#check Manin.unitary_restored_cancellation
#print axioms Manin.unitary_restored_cancellation
#check Manin.unitary_small_powers
#print axioms Manin.unitary_small_powers
#check Manin.unitaryLocal_same
#print axioms Manin.unitaryLocal_same
#check Manin.unitaryLocal_ne
#print axioms Manin.unitaryLocal_ne
#check Manin.unitaryLocal_continuous
#print axioms Manin.unitaryLocal_continuous
#check Manin.unitaryLocal_conductor
#print axioms Manin.unitaryLocal_conductor
#check Manin.unitary_real_phase
#print axioms Manin.unitary_real_phase
#check Manin.unitary_complex_phase
#print axioms Manin.unitary_complex_phase
#check Manin.unitaryGaussian_continuous
#print axioms Manin.unitaryGaussian_continuous
#check Manin.unitaryGaussian_one_ne
#print axioms Manin.unitaryGaussian_one_ne
#check Manin.unitary_test_unit
#print axioms Manin.unitary_test_unit
#check Manin.unitary_test_away
#print axioms Manin.unitary_test_away
#check Manin.unitary_test_conductor
#print axioms Manin.unitary_test_conductor
#check Manin.unitary_test_support
#print axioms Manin.unitary_test_support
#check Manin.unitary_test_outside
#print axioms Manin.unitary_test_outside
#check Manin.unitary_test_one
#print axioms Manin.unitary_test_one
#check Manin.unitary_local_prime
#print axioms Manin.unitary_local_prime
#check Manin.unitary_test_locally_constant
#print axioms Manin.unitary_test_locally_constant
#check Manin.unitary_test_compact
#print axioms Manin.unitary_test_compact
#check Manin.unitary_euler_product
#print axioms Manin.unitary_euler_product
#check Manin.unitaryGamma_diff
#print axioms Manin.unitaryGamma_diff
#check Manin.unitaryGamma_ne
#print axioms Manin.unitaryGamma_ne
#check Manin.unitary_mellin
#print axioms Manin.unitary_mellin
#check Manin.unitary_shell_sum
#print axioms Manin.unitary_shell_sum
#check Manin.unitary_shell_product
#print axioms Manin.unitary_shell_product
#check Manin.unitary_ready
#print axioms Manin.unitary_ready
#check Manin.unitary_global_tate
#print axioms Manin.unitary_global_tate
#check Manin.unitary_lemma_8_1_aux
#print axioms Manin.unitary_lemma_8_1_aux
#check Manin.unitary_lemma_8_1
#print axioms Manin.unitary_lemma_8_1
#check Manin.unitary_tail_units
#print axioms Manin.unitary_tail_units
#check Manin.unitary_finite_ramification
#print axioms Manin.unitary_finite_ramification
#check Manin.unitaryBelow_dvd
#print axioms Manin.unitaryBelow_dvd
#check Manin.unitary_modulus_mono
#print axioms Manin.unitary_modulus_mono
#check Manin.unitary_common_empty
#print axioms Manin.unitary_common_empty
#check Manin.unitary_common_support
#print axioms Manin.unitary_common_support
#check Manin.unitary_common_cover
#print axioms Manin.unitary_common_cover
#check Manin.unitary_trivial_windows
#print axioms Manin.unitary_trivial_windows
#check Manin.unitary_enlarged_windows
#print axioms Manin.unitary_enlarged_windows
#check Manin.unitary_family_windows
#print axioms Manin.unitary_family_windows
#check Manin.unitary_family_global
#print axioms Manin.unitary_family_global
#check Manin.unitary_half_gaussian
#print axioms Manin.unitary_half_gaussian
#check Manin.unitary_real_mellin
#print axioms Manin.unitary_real_mellin
#check Manin.unitary_real_integral
#print axioms Manin.unitary_real_integral
#check Manin.unitary_real_integrable
#print axioms Manin.unitary_real_integrable
#check Manin.unitary_complex_mellin
#print axioms Manin.unitary_complex_mellin
#check Manin.unitary_complex_integral
#print axioms Manin.unitary_complex_integral
#check Manin.unitary_complex_integrable
#print axioms Manin.unitary_complex_integrable
#check Manin.unitary_mellin_all
#print axioms Manin.unitary_mellin_all
#check Manin.unitary_arch_integral
#print axioms Manin.unitary_arch_integral
#check Manin.unitary_frequency
#print axioms Manin.unitary_frequency
#check Manin.unitary_real_parameter
#print axioms Manin.unitary_real_parameter
#check Manin.unitary_complex_parameter
#print axioms Manin.unitary_complex_parameter
#check Manin.unitary_matches_exists
#print axioms Manin.unitary_matches_exists
#check Manin.unitary_simultaneous
#print axioms Manin.unitary_simultaneous
#check Manin.unitaryFiniteBorelSpace
#print axioms Manin.unitaryFiniteBorelSpace
#check Manin.unitaryStratum_zero
#print axioms Manin.unitaryStratum_zero
#check Manin.unitaryStratum_disjoint
#print axioms Manin.unitaryStratum_disjoint
#check Manin.unitaryStratum_union
#print axioms Manin.unitaryStratum_union
#check Manin.unitaryStratum_measurable
#print axioms Manin.unitaryStratum_measurable
#check Manin.unitary_uniformizer_exists
#print axioms Manin.unitary_uniformizer_exists
#check Manin.unitaryStratum_image
#print axioms Manin.unitaryStratum_image
#check Manin.unitary_finite_haar
#print axioms Manin.unitary_finite_haar
#check Manin.unitary_local_norm_one
#print axioms Manin.unitary_local_norm_one
#check Manin.unitary_omitted_integral
#print axioms Manin.unitary_omitted_integral
#check Manin.unitary_local_ratio
#print axioms Manin.unitary_local_ratio
#check Manin.unitary_away_integral
#print axioms Manin.unitary_away_integral
#check Manin.unitary_gaussian_schwartz
#print axioms Manin.unitary_gaussian_schwartz
#check Manin.unitary_schwartz_mul_pow
#print axioms Manin.unitary_schwartz_mul_pow
#check Manin.unitary_real_schwartz
#print axioms Manin.unitary_real_schwartz
#check Manin.unitary_complex_schwartz
#print axioms Manin.unitary_complex_schwartz
#check Manin.unitary_tensor_schwartz
#print axioms Manin.unitary_tensor_schwartz
#check Manin.unitary_gaussian_tensor
#print axioms Manin.unitary_gaussian_tensor
#check Manin.UnitaryCylinderTransport
#check Manin.unitary_real_box
#print axioms Manin.unitary_real_box
#check Manin.unitary_complex_box
#print axioms Manin.unitary_complex_box
#check Manin.unitaryCylinder_measurable
#print axioms Manin.unitaryCylinder_measurable
#check Manin.unitaryCylinder_eventually
#print axioms Manin.unitaryCylinder_eventually
#check Manin.unitary_exhaust
#print axioms Manin.unitary_exhaust
#check Manin.unitary_compact_tail
#print axioms Manin.unitary_compact_tail
#check Manin.unitary_box_mass
#print axioms Manin.unitary_box_mass
#check Manin.unitary_local_L1
#print axioms Manin.unitary_local_L1
#check Manin.unitary_transport_factorization
#print axioms Manin.unitary_transport_factorization
#check Manin.UnitarySchwartzContinuation
#check Manin.unitary_schwartz_continuation
#print axioms Manin.unitary_schwartz_continuation
#check Manin.unitary_simultaneous_of_transport
#print axioms Manin.unitary_simultaneous_of_transport
#check Manin.unitaryInfinityIn_continuous
#print axioms Manin.unitaryInfinityIn_continuous
#check Manin.unitaryInfinityOut_real
#print axioms Manin.unitaryInfinityOut_real
#check Manin.unitaryInfinityOut_complex
#print axioms Manin.unitaryInfinityOut_complex
#check Manin.unitaryInfinityOut_continuous
#print axioms Manin.unitaryInfinityOut_continuous
#check Manin.unitaryInfinityIn_finite
#print axioms Manin.unitaryInfinityIn_finite
#check Manin.unitaryInfinityIn_mixed
#print axioms Manin.unitaryInfinityIn_mixed
#check Manin.unitaryInfinityOut_in
#print axioms Manin.unitaryInfinityOut_in
#check Manin.unitaryInfinityIn_out
#print axioms Manin.unitaryInfinityIn_out
#check Manin.unitaryAt_continuous
#print axioms Manin.unitaryAt_continuous
#check Manin.unitaryPlace_injective
#print axioms Manin.unitaryPlace_injective
#check Manin.unitaryPack_continuous
#print axioms Manin.unitaryPack_continuous
#check Manin.unitaryAt_pack
#print axioms Manin.unitaryAt_pack
#check Manin.unitaryAt_outside
#print axioms Manin.unitaryAt_outside
#check Manin.unitaryPack_single
#print axioms Manin.unitaryPack_single
#check Manin.unitaryPack_infinite
#print axioms Manin.unitaryPack_infinite
#check Manin.unitarySelected_mem
#print axioms Manin.unitarySelected_mem
#check Manin.unitarySelected_away
#print axioms Manin.unitarySelected_away
#check Manin.unitaryKernel_compact
#print axioms Manin.unitaryKernel_compact
#check Manin.unitaryCylinder_open
#print axioms Manin.unitaryCylinder_open
#check Manin.unitaryFront_continuous
#print axioms Manin.unitaryFront_continuous
#check Manin.unitaryRead_continuous
#print axioms Manin.unitaryRead_continuous
#check Manin.unitaryFront_arch
#print axioms Manin.unitaryFront_arch
#check Manin.unitaryFront_left
#print axioms Manin.unitaryFront_left
#check Manin.unitaryFront_right
#print axioms Manin.unitaryFront_right
#check Manin.unitaryFront_other
#print axioms Manin.unitaryFront_other
#check Manin.unitaryFront_read
#print axioms Manin.unitaryFront_read
#check Manin.unitaryJoin_continuous
#print axioms Manin.unitaryJoin_continuous
#check Manin.unitaryJoin_arch
#print axioms Manin.unitaryJoin_arch
#check Manin.unitaryJoin_selected
#print axioms Manin.unitaryJoin_selected
#check Manin.unitaryJoin_other
#print axioms Manin.unitaryJoin_other
#check Manin.unitaryRead_join
#print axioms Manin.unitaryRead_join
#check Manin.unitaryBox_subset
#print axioms Manin.unitaryBox_subset
#check Manin.unitaryJoin_left
#print axioms Manin.unitaryJoin_left
#check Manin.unitaryJoin_right
#print axioms Manin.unitaryJoin_right
#check Manin.unitaryJoin_box
#print axioms Manin.unitaryJoin_box
#check Manin.unitaryJoin_omitted
#print axioms Manin.unitaryJoin_omitted
#check Manin.unitaryJoin_additional
#print axioms Manin.unitaryJoin_additional
#check Manin.unitaryJoin_infinity
#print axioms Manin.unitaryJoin_infinity
#check Manin.unitary_cylinder_coordinates
#print axioms Manin.unitary_cylinder_coordinates
#check Manin.unitaryCoordinates
#print axioms Manin.unitaryCoordinates
#check Manin.unitaryAdic_countable
#print axioms Manin.unitaryAdic_countable
#check Manin.unitaryFinite_countable
#print axioms Manin.unitaryFinite_countable
#check Manin.unitaryIdele_countable
#print axioms Manin.unitaryIdele_countable
#check Manin.unitary_real_scaling
#print axioms Manin.unitary_real_scaling
#check Manin.unitary_complex_scaling
#print axioms Manin.unitary_complex_scaling
#check Manin.unitaryLift_val
#print axioms Manin.unitaryLift_val
#check Manin.unitaryLift_ne
#print axioms Manin.unitaryLift_ne
#check Manin.unitaryLift_measurable
#print axioms Manin.unitaryLift_measurable
#check Manin.unitaryRealBorel
#print axioms Manin.unitaryRealBorel
#check Manin.unitaryComplexBorel
#print axioms Manin.unitaryComplexBorel
#check Manin.unitary_real_sigma
#print axioms Manin.unitary_real_sigma
#check Manin.unitary_real_transport
#print axioms Manin.unitary_real_transport
#check Manin.unitary_real_integrable_iff
#print axioms Manin.unitary_real_integrable_iff
#check Manin.unitary_real_left
#print axioms Manin.unitary_real_left
#check Manin.unitary_real_mass
#print axioms Manin.unitary_real_mass
#check Manin.unitary_complex_sigma
#print axioms Manin.unitary_complex_sigma
#check Manin.unitary_complex_transport
#print axioms Manin.unitary_complex_transport
#check Manin.unitary_complex_integrable_iff
#print axioms Manin.unitary_complex_integrable_iff
#check Manin.unitary_complex_left
#print axioms Manin.unitary_complex_left
#check Manin.unitary_complex_mass
#print axioms Manin.unitary_complex_mass
#check Manin.unitary_restrict_sigmaFinite
#print axioms Manin.unitary_restrict_sigmaFinite
#check Manin.unitary_compare_haar
#print axioms Manin.unitary_compare_haar
#check Manin.unitaryIdeleBorelSpace
#print axioms Manin.unitaryIdeleBorelSpace
#check Manin.unitary_local_compact
#print axioms Manin.unitary_local_compact
#check Manin.unitary_tail_probability
#print axioms Manin.unitary_tail_probability
#check Manin.unitary_block_mass
#print axioms Manin.unitary_block_mass
#check Manin.unitary_product_mass
#print axioms Manin.unitary_product_mass
#check Manin.unitary_product_invariant
#print axioms Manin.unitary_product_invariant
#check Manin.unitary_product_sigma
#print axioms Manin.unitary_product_sigma
#check Manin.unitary_cylinder_measure
#print axioms Manin.unitary_cylinder_measure
#check Manin.unitaryTailBorel
#print axioms Manin.unitaryTailBorel
#check Manin.unitary_real_countable
#print axioms Manin.unitary_real_countable
#check Manin.unitary_complex_countable
#print axioms Manin.unitary_complex_countable
#check Manin.unitary_tail_countable
#print axioms Manin.unitary_tail_countable
#check Manin.unitaryJoin_factors
#print axioms Manin.unitaryJoin_factors
#check Manin.unitaryInfinity_factors
#print axioms Manin.unitaryInfinity_factors
#check Manin.unitary_real_fubini
#print axioms Manin.unitary_real_fubini
#check Manin.unitary_complex_fubini
#print axioms Manin.unitary_complex_fubini
#check Manin.unitary_infinite_fubini
#print axioms Manin.unitary_infinite_fubini
#check Manin.unitary_block_fubini
#print axioms Manin.unitary_block_fubini
#check Manin.unitary_cylinder_transport
#print axioms Manin.unitary_cylinder_transport
#check Manin.unitary_factorization_of_full_zeta
#print axioms Manin.unitary_factorization_of_full_zeta
#check Manin.unitary_infinite_L1
#print axioms Manin.unitary_infinite_L1
#check Manin.unitary_block_L1
#print axioms Manin.unitary_block_L1
#check Manin.unitary_simultaneous_of_continuation
#print axioms Manin.unitary_simultaneous_of_continuation
#check Manin.unitaryBox_compact_interior
#print axioms Manin.unitaryBox_compact_interior
#check Manin.unitaryIdele_locallyCompact
#print axioms Manin.unitaryIdele_locallyCompact
#check Manin.unitaryBox_mass
#print axioms Manin.unitaryBox_mass
#check Manin.unitaryHaar_exists_unique
#print axioms Manin.unitaryHaar_exists_unique
#check Manin.unitaryHaar_cylinders
#print axioms Manin.unitaryHaar_cylinders
#check Manin.unitary_test_at_zero
#print axioms Manin.unitary_test_at_zero
#check Manin.unitary_pure_test
#print axioms Manin.unitary_pure_test
#check Manin.unitary_class_module
#print axioms Manin.unitary_class_module
#check Manin.unitary_class_line
#print axioms Manin.unitary_class_line
#check Manin.unitary_specialize_tate
#print axioms Manin.unitary_specialize_tate
#check Manin.unitary_full_group
#print axioms Manin.unitary_full_group
#check Manin.unitary_voight_residue
#print axioms Manin.unitary_voight_residue
#check Manin.unitary_voight_apply
#print axioms Manin.unitary_voight_apply
#check Manin.unitary_kato_apply
#print axioms Manin.unitary_kato_apply
#check Manin.unitary_simultaneous_of_literature
#print axioms Manin.unitary_simultaneous_of_literature
#check Manin.unitary_exceptional_decay
#print axioms Manin.unitary_exceptional_decay
#check Manin.unitary_cheb_decay
#print axioms Manin.unitary_cheb_decay
#check Manin.unitary_scale_top
#print axioms Manin.unitary_scale_top
#check Manin.unitary_li_bound
#print axioms Manin.unitary_li_bound
#check Manin.unitary_li_linear
#print axioms Manin.unitary_li_linear
#check Manin.unitary_identity_primes
#print axioms Manin.unitary_identity_primes
#check Manin.unitary_degree_one_primes
#print axioms Manin.unitary_degree_one_primes
#check Manin.unitary_identity_density
#print axioms Manin.unitary_identity_density
#check Manin.unitary_split_estimate
#print axioms Manin.unitary_split_estimate
#check Manin.unitary_exclude_estimate
#print axioms Manin.unitary_exclude_estimate
#check Manin.unitary_mem_below
#print axioms Manin.unitary_mem_below
#check Manin.unitary_mem_window
#print axioms Manin.unitary_mem_window
#check Manin.unitary_below_mono
#print axioms Manin.unitary_below_mono
#check Manin.unitary_boundary
#print axioms Manin.unitary_boundary
#check Manin.unitary_below_estimate
#print axioms Manin.unitary_below_estimate
#check Manin.unitary_window_ratio
#print axioms Manin.unitary_window_ratio
#check Manin.unitary_split_window_ratio
#print axioms Manin.unitary_split_window_ratio
#check Manin.unitary_count_div_top
#print axioms Manin.unitary_count_div_top
#check Manin.unitary_error_limit
#print axioms Manin.unitary_error_limit
#check Manin.unitary_reciprocal_limit
#print axioms Manin.unitary_reciprocal_limit
#check Manin.unitary_window_mass
#print axioms Manin.unitary_window_mass
#check Manin.unitary_split_window_mass
#print axioms Manin.unitary_split_window_mass
#check Manin.unitary_mem_dyadic
#print axioms Manin.unitary_mem_dyadic
#check Manin.unitary_dyadic_subset
#print axioms Manin.unitary_dyadic_subset
#check Manin.unitary_dyadic_inner
#print axioms Manin.unitary_dyadic_inner
#check Manin.unitary_dyadic_mass
#print axioms Manin.unitary_dyadic_mass
#check Manin.unitary_centers
#print axioms Manin.unitary_centers
#check Manin.unitary_gamma_pos
#print axioms Manin.unitary_gamma_pos
#check Manin.unitary_last_block
#print axioms Manin.unitary_last_block
#check Manin.unitary_block_bounds
#print axioms Manin.unitary_block_bounds
#check Manin.unitary_block_gap
#print axioms Manin.unitary_block_gap
#check Manin.unitary_block_slots
#print axioms Manin.unitary_block_slots
#check Manin.unitary_block_decay
#print axioms Manin.unitary_block_decay
#check Manin.unitary_round_reciprocal_bound
#print axioms Manin.unitary_round_reciprocal_bound
#check Manin.unitary_round_reciprocal
#print axioms Manin.unitary_round_reciprocal
#check Manin.unitary_round_exp
#print axioms Manin.unitary_round_exp
#check Manin.unitary_round_log_loss
#print axioms Manin.unitary_round_log_loss
#check Manin.unitary_round_log_loss_small
#print axioms Manin.unitary_round_log_loss_small
#check Manin.unitary_slot_bounds
#print axioms Manin.unitary_slot_bounds
#check Manin.unitary_slot_scale
#print axioms Manin.unitary_slot_scale
#check Manin.unitary_slot_gap
#print axioms Manin.unitary_slot_gap
#check Manin.unitary_slot_disjoint
#print axioms Manin.unitary_slot_disjoint
#check Manin.unitary_labeled_slots
#print axioms Manin.unitary_labeled_slots
#check Manin.unitary_slot_power
#print axioms Manin.unitary_slot_power
#check Manin.unitary_last_scale
#print axioms Manin.unitary_last_scale
#check Manin.unitary_slot_mass
#print axioms Manin.unitary_slot_mass
#check Manin.unitary_slot_uniform
#print axioms Manin.unitary_slot_uniform
#check Manin.unitary_split_slot_size
#print axioms Manin.unitary_split_slot_size
#check Manin.unitary_interval_lower
#print axioms Manin.unitary_interval_lower
#check Manin.unitary_twice_uniform
#print axioms Manin.unitary_twice_uniform
#check Manin.unitary_marked_windows
#print axioms Manin.unitary_marked_windows
#check Manin.unitary_cost
#print axioms Manin.unitary_cost
#check Manin.unitary_depth_floor
#print axioms Manin.unitary_depth_floor
#check Manin.unitary_slot_loss
#print axioms Manin.unitary_slot_loss
#check Manin.unitary_slot_base
#print axioms Manin.unitary_slot_base
#check Manin.unitary_split_fiber
#print axioms Manin.unitary_split_fiber
#check Manin.unitary_fiber_below
#print axioms Manin.unitary_fiber_below
#check Manin.unitary_rational_norm
#print axioms Manin.unitary_rational_norm
#check Manin.unitary_base_choice
#print axioms Manin.unitary_base_choice
#check Manin.unitary_artin_class
#print axioms Manin.unitary_artin_class
#check Manin.unitary_distinguished
#print axioms Manin.unitary_distinguished
#check Manin.unitary_marking_primes
#print axioms Manin.unitary_marking_primes
#check Manin.unitaryRayDensity_pos
#print axioms Manin.unitaryRayDensity_pos
#check Manin.unitary_ray_estimate
#print axioms Manin.unitary_ray_estimate
#check Manin.unitary_ray_prefix
#print axioms Manin.unitary_ray_prefix
#check Manin.unitary_ray_uniform
#print axioms Manin.unitary_ray_uniform
#check Manin.unitary_ray_linear
#print axioms Manin.unitary_ray_linear
#check Manin.unitary_ray_class_linear
#print axioms Manin.unitary_ray_class_linear
#check Manin.unitary_mem_ray_box
#print axioms Manin.unitary_mem_ray_box
#check Manin.unitary_ray_multiply_mem
#print axioms Manin.unitary_ray_multiply_mem
#check Manin.unitary_ray_division
#print axioms Manin.unitary_ray_division
#check Manin.unitary_ray_division_card
#print axioms Manin.unitary_ray_division_card
#check Manin.unitary_mem_above
#print axioms Manin.unitary_mem_above
#check Manin.unitary_above_card
#print axioms Manin.unitary_above_card
#check Manin.unitary_local_zeta_inv
#print axioms Manin.unitary_local_zeta_inv
#check Manin.unitary_local_zeta_pos
#print axioms Manin.unitary_local_zeta_pos
#check Manin.unitary_ray_residue
#print axioms Manin.unitary_ray_residue
#check Manin.unitary_interval_subset
#print axioms Manin.unitary_interval_subset
#check Manin.unitary_ray_interval
#print axioms Manin.unitary_ray_interval
#check Manin.unitary_interval_uniform
#print axioms Manin.unitary_interval_uniform
#check Manin.unitary_tuple_norm_pos
#print axioms Manin.unitary_tuple_norm_pos
#check Manin.unitary_times_norm
#print axioms Manin.unitary_times_norm
#check Manin.unitary_times_inj
#print axioms Manin.unitary_times_inj
#check Manin.unitary_times_exists
#print axioms Manin.unitary_times_exists
#check Manin.unitary_div_volume
#print axioms Manin.unitary_div_volume
#check Manin.unitary_div_top
#print axioms Manin.unitary_div_top
#check Manin.unitary_population_division
#print axioms Manin.unitary_population_division
#check Manin.unitary_limit_division
#print axioms Manin.unitary_limit_division
#check Manin.unitary_boxes_card
#print axioms Manin.unitary_boxes_card
#check Manin.unitary_boxes_limit
#print axioms Manin.unitary_boxes_limit
#check Manin.unitary_box_main_pos
#print axioms Manin.unitary_box_main_pos
#check Manin.unitary_boxes_bound
#print axioms Manin.unitary_boxes_bound
#check Manin.unitary_volume_pos
#print axioms Manin.unitary_volume_pos
#check Manin.unitary_div_bound
#print axioms Manin.unitary_div_bound
#check Manin.unitary_mem_places
#print axioms Manin.unitary_mem_places
#check Manin.unitary_places_card
#print axioms Manin.unitary_places_card
#check Manin.unitary_place_dvd
#print axioms Manin.unitary_place_dvd
#check Manin.unitary_place_norm
#print axioms Manin.unitary_place_norm
#check Manin.unitary_place_norm_dvd_cases
#print axioms Manin.unitary_place_norm_dvd_cases
#check Manin.unitary_place_norm_cases
#print axioms Manin.unitary_place_norm_cases
#check Manin.unitary_dvd_tuple_iff
#print axioms Manin.unitary_dvd_tuple_iff
#check Manin.unitary_no_hits
#print axioms Manin.unitary_no_hits
#check Manin.unitary_omitted_not_dvd
#print axioms Manin.unitary_omitted_not_dvd
#check Manin.unitary_atom_ne
#print axioms Manin.unitary_atom_ne
#check Manin.unitary_atom_same
#print axioms Manin.unitary_atom_same
#check Manin.unitary_atom_norm
#print axioms Manin.unitary_atom_norm
#check Manin.unitary_atom_dvd
#print axioms Manin.unitary_atom_dvd
#check Manin.unitary_hits_atom_iff
#print axioms Manin.unitary_hits_atom_iff
#check Manin.unitary_hits_atom
#print axioms Manin.unitary_hits_atom
#check Manin.unitary_collision_iff
#print axioms Manin.unitary_collision_iff
#check Manin.unitary_unique_hit
#print axioms Manin.unitary_unique_hit
#check Manin.unitary_places_product
#print axioms Manin.unitary_places_product
#check Manin.unitary_avoid_limit
#print axioms Manin.unitary_avoid_limit
#check Manin.unitary_sieve_step
#print axioms Manin.unitary_sieve_step
#check Manin.unitary_finite_sieve
#print axioms Manin.unitary_finite_sieve
#check Manin.unitary_population_mono
#print axioms Manin.unitary_population_mono
#check Manin.unitary_population_cover
#print axioms Manin.unitary_population_cover
#check Manin.unitary_population_or
#print axioms Manin.unitary_population_or
#check Manin.unitary_prime_bound
#print axioms Manin.unitary_prime_bound
#check Manin.unitary_square_bound
#print axioms Manin.unitary_square_bound
#check Manin.unitary_sieve_factor_pos
#print axioms Manin.unitary_sieve_factor_pos
#check Manin.unitary_sieve_factor_bound
#print axioms Manin.unitary_sieve_factor_bound
#check Manin.unitary_sieve_product
#print axioms Manin.unitary_sieve_product
#check Manin.unitary_sieve_cover
#print axioms Manin.unitary_sieve_cover
#check Manin.unitary_sieve_limit
#print axioms Manin.unitary_sieve_limit
#check Manin.unitary_square_tail
#print axioms Manin.unitary_square_tail
#check Manin.unitary_scalar_pos
#print axioms Manin.unitary_scalar_pos
#check Manin.unitary_scalar
#print axioms Manin.unitary_scalar
#check Manin.unitary_vary_classes
#print axioms Manin.unitary_vary_classes
#check Manin.unitary_scalar_lower
#print axioms Manin.unitary_scalar_lower
#check Manin.unitary_weight_one
#print axioms Manin.unitary_weight_one
#check Manin.unitary_chebyshev
#print axioms Manin.unitary_chebyshev
#check Manin.unitary_log_reciprocal
#print axioms Manin.unitary_log_reciprocal
#check Manin.unitary_log_bound
#print axioms Manin.unitary_log_bound
#check Manin.unitary_prescription_norm
#print axioms Manin.unitary_prescription_norm
#check Manin.unitary_prescription_dvd
#print axioms Manin.unitary_prescription_dvd
#check Manin.unitary_prescription_free
#print axioms Manin.unitary_prescription_free
#check Manin.unitary_prescription
#print axioms Manin.unitary_prescription
#check Manin.unitary_prescription_population
#print axioms Manin.unitary_prescription_population
#check Manin.unitary_residual_bound
#print axioms Manin.unitary_residual_bound
#check Manin.unitary_residual_limit
#print axioms Manin.unitary_residual_limit
#check Manin.unitary_prime_weight
#print axioms Manin.unitary_prime_weight
#check Manin.unitary_log_weight
#print axioms Manin.unitary_log_weight
#check Manin.unitary_marking_linear
#print axioms Manin.unitary_marking_linear
#check Manin.unitary_original_top
#print axioms Manin.unitary_original_top
#check Manin.unitary_div_weights
#print axioms Manin.unitary_div_weights
#check Manin.unitary_least_slot
#print axioms Manin.unitary_least_slot
#check Manin.unitary_slot_reciprocals
#print axioms Manin.unitary_slot_reciprocals
#check Manin.unitary_disjoint_control
#print axioms Manin.unitary_disjoint_control
#check Manin.unitary_margin_loss
#print axioms Manin.unitary_margin_loss
#check Manin.unitary_slot_margins
#print axioms Manin.unitary_slot_margins
#check Manin.unitary_endpoint
#print axioms Manin.unitary_endpoint
#check Manin.unitary_endpoint_slot
#print axioms Manin.unitary_endpoint_slot
#check Manin.unitary_endpoint_round
#print axioms Manin.unitary_endpoint_round
#check Manin.unitary_endpoint_final
#print axioms Manin.unitary_endpoint_final
#check Manin.unitary_endpoint_vanish
#print axioms Manin.unitary_endpoint_vanish
#check Manin.unitary_deletion_bound
#print axioms Manin.unitary_deletion_bound
#check Manin.unitary_deletion_small
#print axioms Manin.unitary_deletion_small
#check Manin.unitary_strip
#print axioms Manin.unitary_strip
#check Manin.unitary_strip_product
#print axioms Manin.unitary_strip_product
#check Manin.unitary_strip_relative
#print axioms Manin.unitary_strip_relative
#check Manin.unitary_ratio
#print axioms Manin.unitary_ratio
#check Manin.unitary_ratio_prior
#print axioms Manin.unitary_ratio_prior
#check Manin.unitary_ratio_bound
#print axioms Manin.unitary_ratio_bound
#check Manin.unitary_endpoint_volume
#print axioms Manin.unitary_endpoint_volume
#check Manin.unitary_enlarged_subset
#print axioms Manin.unitary_enlarged_subset
#check Manin.unitary_prescription_scale
#print axioms Manin.unitary_prescription_scale
#check Manin.unitary_enlarged_prescription
#print axioms Manin.unitary_enlarged_prescription
#check Manin.unitary_enlarged_bound
#print axioms Manin.unitary_enlarged_bound
#check Manin.unitary_enlarged_card
#print axioms Manin.unitary_enlarged_card
#check Manin.unitary_enlarged_unused
#print axioms Manin.unitary_enlarged_unused
#check Manin.unitary_grid
#print axioms Manin.unitary_grid
#check Manin.unitary_round_error
#print axioms Manin.unitary_round_error
#check Manin.unitary_grid_admissible
#print axioms Manin.unitary_grid_admissible
#check Manin.unitary_grid_slots
#print axioms Manin.unitary_grid_slots
#check Manin.unitary_scale_of_slot
#print axioms Manin.unitary_scale_of_slot
#check Manin.unitary_scale_bounds
#print axioms Manin.unitary_scale_bounds
#check Manin.unitary_scale_gap
#print axioms Manin.unitary_scale_gap
#check Manin.unitary_scale_cost
#print axioms Manin.unitary_scale_cost
#check Manin.unitary_scale_beta
#print axioms Manin.unitary_scale_beta
#check Manin.unitary_scale_power
#print axioms Manin.unitary_scale_power
#check Manin.unitary_scale_depth
#print axioms Manin.unitary_scale_depth
#check Manin.unitary_scale_decay
#print axioms Manin.unitary_scale_decay
#check Manin.unitary_contact_weights
#print axioms Manin.unitary_contact_weights
#check Manin.unitary_contact_restrict
#print axioms Manin.unitary_contact_restrict
#check Manin.unitary_split_contact
#print axioms Manin.unitary_split_contact
#check Manin.unitary_full_contact
#print axioms Manin.unitary_full_contact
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
#check Manin.unitary_actual_cusp_support
#print axioms Manin.unitary_actual_cusp_support
#check Manin.unitary_actual_cusp_mem
#print axioms Manin.unitary_actual_cusp_mem
#check Manin.unitary_actual_cusp_count
#print axioms Manin.unitary_actual_cusp_count
#check Manin.unitary_actual_cusp_prime
#print axioms Manin.unitary_actual_cusp_prime
#check Manin.unitary_actual_cusp_log
#print axioms Manin.unitary_actual_cusp_log
#check Manin.unitary_actual_cusp_strip
#print axioms Manin.unitary_actual_cusp_strip
#check Manin.unitary_actual_cusp_division
#print axioms Manin.unitary_actual_cusp_division
#check Manin.unitary_actual_cusp_loss
#print axioms Manin.unitary_actual_cusp_loss
#check Manin.unitary_actual_cusp_prescription
#print axioms Manin.unitary_actual_cusp_prescription
#check Manin.unitary_actual_cusp_enlarged
#print axioms Manin.unitary_actual_cusp_enlarged
#check Manin.unitary_actual_cusp_deletion
#print axioms Manin.unitary_actual_cusp_deletion
#check Manin.unitary_actual_volume_conductor
#print axioms Manin.unitary_actual_volume_conductor
#check Manin.unitary_actual_volume_residue
#print axioms Manin.unitary_actual_volume_residue
#check Manin.unitary_actual_volume_rows
#print axioms Manin.unitary_actual_volume_rows
#check Manin.unitary_actual_volume_zero
#print axioms Manin.unitary_actual_volume_zero
#check Manin.unitary_actual_volume_untwisted
#print axioms Manin.unitary_actual_volume_untwisted
#check Manin.unitary_actual_volume_bound
#print axioms Manin.unitary_actual_volume_bound
#check Manin.unitary_actual_volume
#print axioms Manin.unitary_actual_volume
#check Manin.unitary_actual_volume_at_conductor
#print axioms Manin.unitary_actual_volume_at_conductor
#check Manin.unitary_actual_cusp_partial
#print axioms Manin.unitary_actual_cusp_partial
#check Manin.unitary_actual_cusp_insertion
#print axioms Manin.unitary_actual_cusp_insertion
#check Manin.unitary_actual_cusp_small_euler
#print axioms Manin.unitary_actual_cusp_small_euler
#check Manin.unitary_actual_cusp_small_insertion
#print axioms Manin.unitary_actual_cusp_small_insertion
#check Manin.unitary_actual_cusp_large_insertion
#print axioms Manin.unitary_actual_cusp_large_insertion
#check Manin.unitary_actual_cusp_combine
#print axioms Manin.unitary_actual_cusp_combine
#check Manin.unitary_actual_volume_peyre
#print axioms Manin.unitary_actual_volume_peyre
#check Manin.unitary_actual_place_errors
#print axioms Manin.unitary_actual_place_errors
#check Manin.unitary_actual_mix_cell
#print axioms Manin.unitary_actual_mix_cell
#check Manin.unitary_actual_mix_mesh
#print axioms Manin.unitary_actual_mix_mesh
#check Manin.unitary_actual_mix_mesh_decay
#print axioms Manin.unitary_actual_mix_mesh_decay
#check Manin.unitary_actual_cusp_fiber_average
#print axioms Manin.unitary_actual_cusp_fiber_average
#check Manin.unitary_actual_mix_dyadic
#print axioms Manin.unitary_actual_mix_dyadic
#check Manin.unitary_actual_mix_parent_mem
#print axioms Manin.unitary_actual_mix_parent_mem
#check Manin.unitary_actual_mix_disjoint
#print axioms Manin.unitary_actual_mix_disjoint
#check Manin.unitary_actual_mix_cover
#print axioms Manin.unitary_actual_mix_cover
#check Manin.unitary_actual_mix_mass
#print axioms Manin.unitary_actual_mix_mass
#check Manin.unitary_actual_mix_frames
#print axioms Manin.unitary_actual_mix_frames
#check Manin.unitary_contact_variation
#print axioms Manin.unitary_contact_variation
#check Manin.unitary_contact_expansion
#print axioms Manin.unitary_contact_expansion
#check Manin.unitary_contact_term_bound
#print axioms Manin.unitary_contact_term_bound
#check Manin.unitary_contact_product_bound
#print axioms Manin.unitary_contact_product_bound
#check Manin.unitary_contact_power_summable
#print axioms Manin.unitary_contact_power_summable
#check Manin.unitary_contact_prime_tail
#print axioms Manin.unitary_contact_prime_tail
#check Manin.unitary_contact_replacement
#print axioms Manin.unitary_contact_replacement
#check Manin.unitary_contact_integral_lower
#print axioms Manin.unitary_contact_integral_lower
#check Manin.unitary_contact_complement_bound
#print axioms Manin.unitary_contact_complement_bound
#check Manin.unitary_contact_box_of_splitting
#print axioms Manin.unitary_contact_box_of_splitting
#check Manin.unitary_contact_tail_tendsto
#print axioms Manin.unitary_contact_tail_tendsto
#check Manin.unitary_contact_replacement_of_exhaustion
#print axioms Manin.unitary_contact_replacement_of_exhaustion
#check Manin.unitary_contact_replacement_uniform
#print axioms Manin.unitary_contact_replacement_uniform
#check Manin.unitary_actual_mix_frames_uniform
#print axioms Manin.unitary_actual_mix_frames_uniform
#check Manin.unitary_actual_mix_cutoff
#print axioms Manin.unitary_actual_mix_cutoff
#check Manin.unitary_actual_mix_limit
#print axioms Manin.unitary_actual_mix_limit
#check Manin.unitary_mark_final_collision_fibre
#print axioms Manin.unitary_mark_final_collision_fibre
#check Manin.unitary_final_collision_decay
#print axioms Manin.unitary_final_collision_decay
#check Manin.unitary_mark_final_collision
#print axioms Manin.unitary_mark_final_collision
#check Manin.unitary_mark_final_support_collision
#print axioms Manin.unitary_mark_final_support_collision
#check Manin.unitary_final_support_collision_norm
#print axioms Manin.unitary_final_support_collision_norm
#check Manin.unitary_mark_final_norm
#print axioms Manin.unitary_mark_final_norm
#check Manin.unitary_mark_final_box_collision
#print axioms Manin.unitary_mark_final_box_collision
#check Manin.unitary_actual_mix_margins
#print axioms Manin.unitary_actual_mix_margins
#check Manin.unitary_actual_mix_cover_margins
#print axioms Manin.unitary_actual_mix_cover_margins
#check Manin.unitary_cyclic_restriction
#print axioms Manin.unitary_cyclic_restriction
#check Manin.unitary_cyclic_restrictions
#print axioms Manin.unitary_cyclic_restrictions
#check Manin.unitary_contact_class_eval
#print axioms Manin.unitary_contact_class_eval
#check Manin.unitary_contact_class_eq
#print axioms Manin.unitary_contact_class_eq
#check Manin.unitary_contact_class_factor
#print axioms Manin.unitary_contact_class_factor
#check Manin.unitary_contact_class_box
#print axioms Manin.unitary_contact_class_box
#check Manin.unitary_residue_lift_eq
#print axioms Manin.unitary_residue_lift_eq
#check Manin.unitary_residue_descent
#print axioms Manin.unitary_residue_descent
#check Manin.unitary_residue_characters
#print axioms Manin.unitary_residue_characters
#check Manin.unitary_residue_artin
#print axioms Manin.unitary_residue_artin
#check Manin.unitary_residue_ray_unique
#print axioms Manin.unitary_residue_ray_unique
#check Manin.unitary_residue_ray_characters
#print axioms Manin.unitary_residue_ray_characters
#check Manin.unitary_selected_local_le
#print axioms Manin.unitary_selected_local_le
#check Manin.unitary_selected_order
#print axioms Manin.unitary_selected_order
#check Manin.unitary_selected_locus
#print axioms Manin.unitary_selected_locus
#check Manin.unitary_selected_orthogonality
#print axioms Manin.unitary_selected_orthogonality
#check Manin.unitary_selected_integral
#print axioms Manin.unitary_selected_integral
#check Manin.unitary_selected_limit
#print axioms Manin.unitary_selected_limit
#check Manin.unitary_contact_support
#print axioms Manin.unitary_contact_support
#check Manin.unitary_contact_parameter
#print axioms Manin.unitary_contact_parameter
#check Manin.unitary_contact_prescribed
#print axioms Manin.unitary_contact_prescribed
#check Manin.unitary_contact_retained_mass
#print axioms Manin.unitary_contact_retained_mass
#check Manin.unitary_contact_box_reindex
#print axioms Manin.unitary_contact_box_reindex
#check Manin.unitary_contact_log_norm
#print axioms Manin.unitary_contact_log_norm
#check Manin.unitary_contact_whole_box
#print axioms Manin.unitary_contact_whole_box
#check Manin.unitary_contact_box_exhaustion
#print axioms Manin.unitary_contact_box_exhaustion
#check Manin.unitary_coarse_fourier_indicator
#print axioms Manin.unitary_coarse_fourier_indicator
#check Manin.unitary_coarse_fourier_mass
#print axioms Manin.unitary_coarse_fourier_mass
#check Manin.unitary_coarse_fourier_integrable
#print axioms Manin.unitary_coarse_fourier_integrable
#check Manin.unitary_coarse_fourier_integral
#print axioms Manin.unitary_coarse_fourier_integral
#check Manin.unitary_coarse_fourier_mean
#print axioms Manin.unitary_coarse_fourier_mean
#check Manin.unitary_coarse_fourier_descend
#print axioms Manin.unitary_coarse_fourier_descend
#check Manin.unitary_coarse_fourier_pullback
#print axioms Manin.unitary_coarse_fourier_pullback
#check Manin.unitary_coarse_fourier_vanish
#print axioms Manin.unitary_coarse_fourier_vanish
#check Manin.unitary_coarse_fourier_new
#print axioms Manin.unitary_coarse_fourier_new
#check Manin.unitary_coarse_fourier_refinement
#print axioms Manin.unitary_coarse_fourier_refinement
#check Manin.unitary_lattice_h1_killed
#print axioms Manin.unitary_lattice_h1_killed
#check Manin.unitary_lattice_h1_finite
#print axioms Manin.unitary_lattice_h1_finite
#check Manin.unitary_permutation_h1
#print axioms Manin.unitary_permutation_h1
#check Manin.unitary_continuous_cocycle_kernel
#print axioms Manin.unitary_continuous_cocycle_kernel
#check Manin.unitary_continuous_cocycle_descend
#print axioms Manin.unitary_continuous_cocycle_descend
#check Manin.unitary_continuous_cocycle_pullback
#print axioms Manin.unitary_continuous_cocycle_pullback
#check Manin.unitary_continuous_cocycle_coboundary_iff
#print axioms Manin.unitary_continuous_cocycle_coboundary_iff
#check Manin.unitaryContinuousOnePullback_bijective
#print axioms Manin.unitaryContinuousOnePullback_bijective
#check Manin.unitaryContinuousH1Equiv
#print axioms Manin.unitaryContinuousH1Equiv
#check Manin.unitaryContinuousH1Equiv_pullback
#print axioms Manin.unitaryContinuousH1Equiv_pullback
#check Manin.unitary_invariants_map
#print axioms Manin.unitary_invariants_map
#check Manin.unitary_invariant_cokernel_equiv_apply
#print axioms Manin.unitary_invariant_cokernel_equiv_apply
#check Manin.unitary_invariant_cokernel_equiv
#print axioms Manin.unitary_invariant_cokernel_equiv
#check Manin.unitary_sign_lattice_h1
#print axioms Manin.unitary_sign_lattice_h1
#check Manin.unitary_h2_inflation_eq_zero
#print axioms Manin.unitary_h2_inflation_eq_zero
#check Manin.unitary_h2_inflation_eq_zero_iff
#print axioms Manin.unitary_h2_inflation_eq_zero_iff
#check Manin.unitary_h2_local_restriction_eq_zero_iff
#print axioms Manin.unitary_h2_local_restriction_eq_zero_iff
#check Manin.unitary_cocycle_local_coboundary_iff
#print axioms Manin.unitary_cocycle_local_coboundary_iff
#check Manin.unitary_finite_cocycle_quotient
#print axioms Manin.unitary_finite_cocycle_quotient
#check Manin.unitary_finite_local_coboundary_iff
#print axioms Manin.unitary_finite_local_coboundary_iff
#check Manin.unitary_continuous_local_coboundary_iff
#print axioms Manin.unitary_continuous_local_coboundary_iff
#check Manin.unitary_boundary_lift_cocycle
#print axioms Manin.unitary_boundary_lift_cocycle
#check Manin.unitary_boundary_connecting_apply
#print axioms Manin.unitary_boundary_connecting_apply
#check Manin.unitary_boundary_connecting
#print axioms Manin.unitary_boundary_connecting
#check Manin.unitaryBoundaryH2Map
#print axioms Manin.unitaryBoundaryH2Map
#check Manin.unitary_boundary_kernel_equiv
#print axioms Manin.unitary_boundary_kernel_equiv
#check Manin.unitary_boundary_kernel_order
#print axioms Manin.unitary_boundary_kernel_order
#check Manin.unitaryContinuousTwoCocycles
#print axioms Manin.unitaryContinuousTwoCocycles
#check Manin.unitaryContinuousTwoCoboundaries
#print axioms Manin.unitaryContinuousTwoCoboundaries
#check Manin.unitaryContinuousH2
#print axioms Manin.unitaryContinuousH2
#check Manin.unitary_continuous_h2_inflation
#print axioms Manin.unitary_continuous_h2_inflation
#check Manin.unitaryContinuousH2Map
#print axioms Manin.unitaryContinuousH2Map
#check Manin.unitary_continuous_boundary_connecting
#print axioms Manin.unitary_continuous_boundary_connecting
#check Manin.unitary_continuous_boundary_kernel_order
#print axioms Manin.unitary_continuous_boundary_kernel_order
#check Manin.unitary_residue_character_trivial
#print axioms Manin.unitary_residue_character_trivial
#check Manin.unitary_residue_localization_ker_le
#print axioms Manin.unitary_residue_localization_ker_le
#check Manin.unitary_sha_le_compactification
#print axioms Manin.unitary_sha_le_compactification
#check Manin.unitary_cusp_select_primes
#print axioms Manin.unitary_cusp_select_primes
#check Manin.unitary_actual_cusp_select
#print axioms Manin.unitary_actual_cusp_select
#check Manin.UnitaryDepthLaw
#print axioms Manin.UnitaryDepthLaw
#check Manin.unitaryDepthTest
#print axioms Manin.unitaryDepthTest
#check Manin.UnitaryPreliminaryDepth
#print axioms Manin.UnitaryPreliminaryDepth
#check Manin.UnitaryInitialSliceError
#print axioms Manin.UnitaryInitialSliceError
#check Manin.UnitaryInitialJointLaw
#print axioms Manin.UnitaryInitialJointLaw
#check Manin.unitaryInitialBad
#print axioms Manin.unitaryInitialBad
#check Manin.unitaryInitialDepthHit
#print axioms Manin.unitaryInitialDepthHit
#check Manin.UnitaryInitialMarginals
#print axioms Manin.UnitaryInitialMarginals
#check Manin.unitary_mark_depth_diagonal
#print axioms Manin.unitary_mark_depth_diagonal
#check Manin.unitary_mark_depth_range
#print axioms Manin.unitary_mark_depth_range
#check Manin.unitary_mark_depth_antitone
#print axioms Manin.unitary_mark_depth_antitone
#check Manin.unitary_mark_preliminary_diagonal
#print axioms Manin.unitary_mark_preliminary_diagonal
#check Manin.unitary_mark_initial_depth_of_average
#print axioms Manin.unitary_mark_initial_depth_of_average
#check Manin.unitary_mark_initial_diagonal
#print axioms Manin.unitary_mark_initial_diagonal
#check Manin.unitary_mark_initial_slice_error
#print axioms Manin.unitary_mark_initial_slice_error
#check Manin.unitary_mark_handoff_diagonal
#print axioms Manin.unitary_mark_handoff_diagonal
#check Manin.unitary_mark_initial_union
#print axioms Manin.unitary_mark_initial_union
#check Manin.unitary_mark_initial_complement
#print axioms Manin.unitary_mark_initial_complement
#check Manin.UnitaryPlaceWeights
#print axioms Manin.UnitaryPlaceWeights
#check Manin.unitaryRestrictSample
#print axioms Manin.unitaryRestrictSample
#check Manin.unitaryActiveContacts
#print axioms Manin.unitaryActiveContacts
#check Manin.unitaryContactDepthLaw
#print axioms Manin.unitaryContactDepthLaw
#check Manin.unitaryDeletionDepth
#print axioms Manin.unitaryDeletionDepth
#check Manin.unitaryContactJointLaw
#print axioms Manin.unitaryContactJointLaw
#check Manin.unitary_restrict_sample_sum
#print axioms Manin.unitary_restrict_sample_sum
#check Manin.unitary_active_contacts
#print axioms Manin.unitary_active_contacts
#check Manin.unitary_mark_deleted_contacts
#print axioms Manin.unitary_mark_deleted_contacts
#check Manin.unitary_mark_contact_tail
#print axioms Manin.unitary_mark_contact_tail
#check Manin.unitary_mark_contact_marginals
#print axioms Manin.unitary_mark_contact_marginals
#check Manin.unitary_mark_contact_complement
#print axioms Manin.unitary_mark_contact_complement
#check Manin.unitaryMarkGood
#print axioms Manin.unitaryMarkGood
#check Manin.unitaryMarkActiveSlots
#print axioms Manin.unitaryMarkActiveSlots
#check Manin.unitary_mark_good_initial
#print axioms Manin.unitary_mark_good_initial
#check Manin.unitary_mark_good_final
#print axioms Manin.unitary_mark_good_final
#check Manin.unitary_mark_restoration_cost
#print axioms Manin.unitary_mark_restoration_cost
#check Manin.unitary_mark_transition_witness
#print axioms Manin.unitary_mark_transition_witness
#check Manin.unitaryFactorMaximum
#print axioms Manin.unitaryFactorMaximum
#check Manin.unitaryFactorDeleted
#print axioms Manin.unitaryFactorDeleted
#check Manin.unitaryFactorDeletion
#print axioms Manin.unitaryFactorDeletion
#check Manin.unitaryFactorTest
#print axioms Manin.unitaryFactorTest
#check Manin.unitaryFactorMass
#print axioms Manin.unitaryFactorMass
#check Manin.unitaryFactorSlots
#print axioms Manin.unitaryFactorSlots
#check Manin.unitaryFactorWitness
#print axioms Manin.unitaryFactorWitness
#check Manin.unitaryFactorHit
#print axioms Manin.unitaryFactorHit
#check Manin.UnitaryFactorComparison
#print axioms Manin.UnitaryFactorComparison
#check Manin.unitaryRoundBad
#print axioms Manin.unitaryRoundBad
#check Manin.unitaryFactorError
#print axioms Manin.unitaryFactorError
#check Manin.UnitaryContactLipschitz
#print axioms Manin.UnitaryContactLipschitz
#check Manin.unitaryBoostError
#print axioms Manin.unitaryBoostError
#check Manin.unitary_factor_deletion_max
#print axioms Manin.unitary_factor_deletion_max
#check Manin.unitary_factor_mass_nonneg
#print axioms Manin.unitary_factor_mass_nonneg
#check Manin.unitary_factor_hit_bound
#print axioms Manin.unitary_factor_hit_bound
#check Manin.unitary_factor_comparison
#print axioms Manin.unitary_factor_comparison
#check Manin.unitary_factor_transition_bound
#print axioms Manin.unitary_factor_transition_bound
#check Manin.unitary_factor_round_bound
#print axioms Manin.unitary_factor_round_bound
#check Manin.unitary_factor_round_final
#print axioms Manin.unitary_factor_round_final
#check Manin.unitary_mark_boost_bound
#print axioms Manin.unitary_mark_boost_bound
#check Manin.unitaryFinalOmitted
#print axioms Manin.unitaryFinalOmitted
#check Manin.unitaryFinalPartial
#print axioms Manin.unitaryFinalPartial
#check Manin.unitaryFinalPartialDepth
#print axioms Manin.unitaryFinalPartialDepth
#check Manin.unitaryFinalBadDepth
#print axioms Manin.unitaryFinalBadDepth
#check Manin.unitaryFinalException
#print axioms Manin.unitaryFinalException
#check Manin.UnitaryTerminalStrong
#print axioms Manin.UnitaryTerminalStrong
#check Manin.unitary_mark_final_omitted
#print axioms Manin.unitary_mark_final_omitted
#check Manin.unitary_mark_final_partial
#print axioms Manin.unitary_mark_final_partial
#check Manin.unitary_mark_final_exception_union
#print axioms Manin.unitary_mark_final_exception_union
#check Manin.unitary_mark_final_partial_exact
#print axioms Manin.unitary_mark_final_partial_exact
#check Manin.unitary_mark_final_partial_mesh
#print axioms Manin.unitary_mark_final_partial_mesh
#check Manin.unitary_mark_final_exception
#print axioms Manin.unitary_mark_final_exception
#check Manin.UnitaryFinalSample
#print axioms Manin.UnitaryFinalSample
#check Manin.UnitaryFinalOrdinary
#print axioms Manin.UnitaryFinalOrdinary
#check Manin.unitaryFinalSplit
#print axioms Manin.unitaryFinalSplit
#check Manin.unitaryFinalLocal
#print axioms Manin.unitaryFinalLocal
#check Manin.unitaryFinalOrdinaryWeight
#print axioms Manin.unitaryFinalOrdinaryWeight
#check Manin.unitaryFinalPlace
#print axioms Manin.unitaryFinalPlace
#check Manin.unitaryFinalSampleEquiv
#print axioms Manin.unitaryFinalSampleEquiv
#check Manin.UnitaryFinalBackground
#print axioms Manin.UnitaryFinalBackground
#check Manin.unitaryFinalBackgroundWeight
#print axioms Manin.unitaryFinalBackgroundWeight
#check Manin.unitaryFinalTest
#print axioms Manin.unitaryFinalTest
#check Manin.unitaryFinalRestricted
#print axioms Manin.unitaryFinalRestricted
#check Manin.UnitaryFinalPointwise
#print axioms Manin.UnitaryFinalPointwise
#check Manin.unitaryFinalRestrictedAverage
#print axioms Manin.unitaryFinalRestrictedAverage
#check Manin.UnitaryFinalSmooth
#print axioms Manin.UnitaryFinalSmooth
#check Manin.unitary_mark_final_lc
#print axioms Manin.unitary_mark_final_lc
#check Manin.unitary_mark_final_split
#print axioms Manin.unitary_mark_final_split
#check Manin.unitary_mark_final_sample
#print axioms Manin.unitary_mark_final_sample
#check Manin.unitary_mark_final_places
#print axioms Manin.unitary_mark_final_places
#check Manin.unitary_mark_final_restore
#print axioms Manin.unitary_mark_final_restore
#check Manin.unitary_mark_final_restore_bound
#print axioms Manin.unitary_mark_final_restore_bound
#check Manin.unitary_mark_final_restricted_cell
#print axioms Manin.unitary_mark_final_restricted_cell
#check Manin.unitary_mark_final_smooth_upper
#print axioms Manin.unitary_mark_final_smooth_upper
#check Manin.unitary_mark_final_smooth
#print axioms Manin.unitary_mark_final_smooth
#check Manin.unitary_mark_final_smooth_uniform
#print axioms Manin.unitary_mark_final_smooth_uniform
#check Manin.UnitaryRestrictedFactorComparison
#print axioms Manin.UnitaryRestrictedFactorComparison
#check Manin.UnitaryRestrictedRoundComparisons
#print axioms Manin.UnitaryRestrictedRoundComparisons
#check Manin.unitary_block_collision
#print axioms Manin.unitary_block_collision
#check Manin.unitary_excluded_card
#print axioms Manin.unitary_excluded_card
#check Manin.unitary_block_weight_cap
#print axioms Manin.unitary_block_weight_cap
#check Manin.unitary_block_collision_rate
#print axioms Manin.unitary_block_collision_rate
#check Manin.unitary_factor_comparison_of_restricted
#print axioms Manin.unitary_factor_comparison_of_restricted
#check Manin.unitary_factor_comparison_round
#print axioms Manin.unitary_factor_comparison_round
#check Manin.unitary_mark_terminal_strong
#print axioms Manin.unitary_mark_terminal_strong
#check Manin.UnitarySection32Smooth
#print axioms Manin.UnitarySection32Smooth
#check Manin.unitary_section32_approximation
#print axioms Manin.unitary_section32_approximation
#check Manin.unitary_mark_final_restricted_complement
#print axioms Manin.unitary_mark_final_restricted_complement
#check Manin.unitary_mark_final_smooth_realization
#print axioms Manin.unitary_mark_final_smooth_realization
#check Manin.UnitaryFrobeniusAt
#print axioms Manin.UnitaryFrobeniusAt
#check Manin.UnitaryClassChebotarev
#print axioms Manin.UnitaryClassChebotarev
#check Manin.UnitaryFrobeniusRealization
#print axioms Manin.UnitaryFrobeniusRealization
#check Manin.unitary_frobenius_coverage
#print axioms Manin.unitary_frobenius_coverage
#check Manin.unitary_frobenius_cyclic_restrictions
#print axioms Manin.unitary_frobenius_cyclic_restrictions
#check Manin.unitary_frobenius_local_coboundary_iff
#print axioms Manin.unitary_frobenius_local_coboundary_iff
#check Manin.unitary_continuous_frobenius_local_coboundary_iff
#print axioms Manin.unitary_continuous_frobenius_local_coboundary_iff
#check Manin.UnitaryExcludedFrame
#print axioms Manin.UnitaryExcludedFrame
#check Manin.UnitaryExcludedFrame.Bounds
#print axioms Manin.UnitaryExcludedFrame.Bounds
#check Manin.unitaryExcludedInteger
#print axioms Manin.unitaryExcludedInteger
#check Manin.unitary_excluded_support
#print axioms Manin.unitary_excluded_support
#check Manin.unitary_excluded_support_cover
#print axioms Manin.unitary_excluded_support_cover
#check Manin.unitary_excluded_support_realization
#print axioms Manin.unitary_excluded_support_realization
#check Manin.unitaryTerminalTime
#print axioms Manin.unitaryTerminalTime
#check Manin.unitaryTerminalCount
#print axioms Manin.unitaryTerminalCount
#check Manin.unitaryTerminalDelta
#print axioms Manin.unitaryTerminalDelta
#check Manin.UnitaryTerminalScaleData
#print axioms Manin.UnitaryTerminalScaleData
#check Manin.unitary_terminal_scale_data
#print axioms Manin.unitary_terminal_scale_data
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
#check Manin.unitary_whole_pole_fiber_classes
#print axioms Manin.unitary_whole_pole_fiber_classes
#check Manin.unitary_whole_pole_fiber
#print axioms Manin.unitary_whole_pole_fiber
#check Manin.unitary_hecke_slice_limit
#print axioms Manin.unitary_hecke_slice_limit
#check Manin.unitary_hecke_haar_exceptional_mass
#print axioms Manin.unitary_hecke_haar_exceptional_mass
#check Manin.unitary_hecke_haar_orbit
#print axioms Manin.unitary_hecke_haar_orbit
#check Manin.unitary_hecke_l2_mixture
#print axioms Manin.unitary_hecke_l2_mixture
#check Manin.unitary_hecke_centered_orbit
#print axioms Manin.unitary_hecke_centered_orbit
#check Manin.unitary_whole_wedge_ne_zero
#print axioms Manin.unitary_whole_wedge_ne_zero
#check Manin.unitary_whole_wedge_annihilator
#print axioms Manin.unitary_whole_wedge_annihilator
#check Manin.unitary_whole_wedge_line_eq_iff
#print axioms Manin.unitary_whole_wedge_line_eq_iff
#check Manin.unitary_whole_wedge_stabilizer
#print axioms Manin.unitary_whole_wedge_stabilizer
#check Manin.unitary_whole_wedge_right_mul
#print axioms Manin.unitary_whole_wedge_right_mul
#check Manin.unitary_whole_wedge_residual
#print axioms Manin.unitary_whole_wedge_residual
#check Manin.unitary_whole_stable_wedge_transport
#print axioms Manin.unitary_whole_stable_wedge_transport
#check Manin.UnitaryWholeBlockSlot.Geometry.child
#print axioms Manin.UnitaryWholeBlockSlot.Geometry.child
#check Manin.UnitaryWholeBlockSlot.pole_mass
#print axioms Manin.UnitaryWholeBlockSlot.pole_mass
#check Manin.UnitaryWholeBlockSlot.Geometry.class_or_child
#print axioms Manin.UnitaryWholeBlockSlot.Geometry.class_or_child
#check Manin.unitary_whole_block_step
#print axioms Manin.unitary_whole_block_step
#check Manin.unitary_house_matrix_box
#print axioms Manin.unitary_house_matrix_box
#check Manin.unitary_house_cleared_list
#print axioms Manin.unitary_house_cleared_list
#check Manin.unitary_house_insertion_list
#print axioms Manin.unitary_house_insertion_list
#check Manin.unitary_house_chart_fiber
#print axioms Manin.unitary_house_chart_fiber
#check Manin.unitary_house_chart_multiplicity
#print axioms Manin.unitary_house_chart_multiplicity
#check Manin.unitary_hecke_double_average
#print axioms Manin.unitary_hecke_double_average
#check Manin.unitary_hecke_haar_lift
#print axioms Manin.unitary_hecke_haar_lift
#check Manin.unitary_hecke_root_index_lifts
#print axioms Manin.unitary_hecke_root_index_lifts
#check Manin.unitary_hecke_evaluation_of_haar
#print axioms Manin.unitary_hecke_evaluation_of_haar
#check Manin.unitary_hecke_haar_twist
#print axioms Manin.unitary_hecke_haar_twist
#check Manin.unitary_hecke_haar_push
#print axioms Manin.unitary_hecke_haar_push
#check Manin.unitary_whole_wedge_coord_ne_zero
#print axioms Manin.unitary_whole_wedge_coord_ne_zero
#check Manin.unitary_whole_wedge_house
#print axioms Manin.unitary_whole_wedge_house
#check Manin.unitary_whole_coordinate_norm
#print axioms Manin.unitary_whole_coordinate_norm
#check Manin.unitary_whole_wedge_cleared_house
#print axioms Manin.unitary_whole_wedge_cleared_house
#check Manin.unitary_whole_wedge_pole_strict
#print axioms Manin.unitary_whole_wedge_pole_strict
#check Manin.unitary_hecke_uniform_constants
#print axioms Manin.unitary_hecke_uniform_constants
#check Manin.unitary_hecke_uniform_of_haar
#print axioms Manin.unitary_hecke_uniform_of_haar
#check Manin.unitary_whole_local_coordinate_mem
#print axioms Manin.unitary_whole_local_coordinate_mem
#check Manin.unitary_whole_wedge_local_integral
#print axioms Manin.unitary_whole_wedge_local_integral
#check Manin.unitary_hecke_counting_chart
#print axioms Manin.unitary_hecke_counting_chart
#check Manin.unitary_hecke_chart_rescale
#print axioms Manin.unitary_hecke_chart_rescale
#check Manin.unitary_hecke_house_chart
#print axioms Manin.unitary_hecke_house_chart
#check Manin.unitary_whole_leading_coefficient
#print axioms Manin.unitary_whole_leading_coefficient
#check Manin.unitary_whole_exceptional_integer
#print axioms Manin.unitary_whole_exceptional_integer
#check Manin.unitary_whole_class_exceptional
#print axioms Manin.unitary_whole_class_exceptional
#check Manin.unitary_dyadic_support_rate
#print axioms Manin.unitary_dyadic_support_rate
#check Manin.unitary_uniform_subset_nonneg
#print axioms Manin.unitary_uniform_subset_nonneg
#check Manin.unitary_uniform_subset_mass
#print axioms Manin.unitary_uniform_subset_mass
#check Manin.unitary_uniform_subset_l2
#print axioms Manin.unitary_uniform_subset_l2
#check Manin.unitary_contact_projection_coset
#print axioms Manin.unitary_contact_projection_coset
#check Manin.unitary_uniform_triple_coset
#print axioms Manin.unitary_uniform_triple_coset
#check Manin.unitary_dyadic_triple_coset_support
#print axioms Manin.unitary_dyadic_triple_coset_support
#check Manin.unitary_dyadic_triple_coset_of_rate
#print axioms Manin.unitary_dyadic_triple_coset_of_rate
#check Manin.unitary_dyadic_largest_coset
#print axioms Manin.unitary_dyadic_largest_coset
#check Manin.unitary_dyadic_sixfold_lift
#print axioms Manin.unitary_dyadic_sixfold_lift
#check Manin.unitary_dyadic_coset_count
#print axioms Manin.unitary_dyadic_coset_count
#check Manin.unitary_dyadic_support_sixfold
#print axioms Manin.unitary_dyadic_support_sixfold
#check Manin.unitary_rising_basis_monic
#print axioms Manin.unitary_rising_basis_monic
#check Manin.unitary_power_to_rising_exists
#print axioms Manin.unitary_power_to_rising_exists
#check Manin.unitary_dyadic_rising_polynomial_difference
#print axioms Manin.unitary_dyadic_rising_polynomial_difference
#check Manin.unitary_dyadic_power_polynomial_difference
#print axioms Manin.unitary_dyadic_power_polynomial_difference
#check Manin.unitary_iter_diff_word
#print axioms Manin.unitary_iter_diff_word
#check Manin.unitary_difference_pair_word
#print axioms Manin.unitary_difference_pair_word
#check Manin.unitary_leading_scalar_word
#print axioms Manin.unitary_leading_scalar_word
#check Manin.unitary_iter_diff_eq_fwdDiff
#print axioms Manin.unitary_iter_diff_eq_fwdDiff
#check Manin.unitary_power_leading_word
#print axioms Manin.unitary_power_leading_word
#check Manin.unitary_finite_field_vector_polynomial_sum_zero
#print axioms Manin.unitary_finite_field_vector_polynomial_sum_zero
#check Manin.unitary_zmod_polynomial_orbit_sum_zero
#print axioms Manin.unitary_zmod_polynomial_orbit_sum_zero
#check Manin.unitary_root_lift_power
#print axioms Manin.unitary_root_lift_power
#check Manin.unitary_root_lift_pow_ne_one
#print axioms Manin.unitary_root_lift_pow_ne_one
#check Manin.unitary_root_lift_section_obstruction
#print axioms Manin.unitary_root_lift_section_obstruction
#check Manin.unitary_root_lift_prime_power_coefficient
#print axioms Manin.unitary_root_lift_prime_power_coefficient
#check Manin.unitary_root_lift_prime_section_obstruction
#print axioms Manin.unitary_root_lift_prime_section_obstruction
#check Manin.unitary_vector_polynomial_coeff_zero
#print axioms Manin.unitary_vector_polynomial_coeff_zero
#check Manin.unitary_vector_polynomial_coeff_mem
#print axioms Manin.unitary_vector_polynomial_coeff_mem
#check Manin.unitary_root_orbit_span
#print axioms Manin.unitary_root_orbit_span
#check Manin.unitary_bounded_mul_word_mul
#print axioms Manin.unitary_bounded_mul_word_mul
#check Manin.unitary_bounded_mul_word_conjugate
#print axioms Manin.unitary_bounded_mul_word_conjugate
#check Manin.unitary_orbit_conjugation_word
#print axioms Manin.unitary_orbit_conjugation_word
#check Manin.unitary_orbit_basis_finset
#print axioms Manin.unitary_orbit_basis_finset
#check Manin.unitary_orbit_sparse_expansion
#print axioms Manin.unitary_orbit_sparse_expansion
#check Manin.unitary_orbit_word_bound
#print axioms Manin.unitary_orbit_word_bound
#check Manin.unitary_orbit_lift_word_bound
#print axioms Manin.unitary_orbit_lift_word_bound
#check Manin.unitary_perfect_bracket_width
#print axioms Manin.unitary_perfect_bracket_width
#check Manin.unitary_layer_word_inv
#print axioms Manin.unitary_layer_word_inv
#check Manin.unitary_layer_commutator_word
#print axioms Manin.unitary_layer_commutator_word
#check Manin.unitary_layer_step
#print axioms Manin.unitary_layer_step
#check Manin.unitaryLayerBudget_eq_sum_range
#print axioms Manin.unitaryLayerBudget_eq_sum_range
#check Manin.unitary_all_layer_representatives
#print axioms Manin.unitary_all_layer_representatives
#check Manin.unitary_layer_correction
#print axioms Manin.unitary_layer_correction
#check Manin.unitary_all_layer_word_bound
#print axioms Manin.unitary_all_layer_word_bound
#check Manin.unitary_all_layer_word_bound_of_perfect
#print axioms Manin.unitary_all_layer_word_bound_of_perfect
#check Manin.unitary_four_way_nonneg
#print axioms Manin.unitary_four_way_nonneg
#check Manin.unitary_four_way_symmetric
#print axioms Manin.unitary_four_way_symmetric
#check Manin.unitary_four_way_mass
#print axioms Manin.unitary_four_way_mass
#check Manin.unitary_reflect_residue_push
#print axioms Manin.unitary_reflect_residue_push
#check Manin.unitary_four_way_residue_cap
#print axioms Manin.unitary_four_way_residue_cap
#check Manin.UnitaryDyadicLaw.fourWay
#print axioms Manin.UnitaryDyadicLaw.fourWay
#check Manin.unitary_counting_young_right
#print axioms Manin.unitary_counting_young_right
#check Manin.unitary_four_way_quarter_left
#print axioms Manin.unitary_four_way_quarter_left
#check Manin.unitary_four_way_l2_lower
#print axioms Manin.unitary_four_way_l2_lower
#check Manin.unitary_four_way_square_pointwise
#print axioms Manin.unitary_four_way_square_pointwise
#check Manin.unitary_four_way_square_l2_lower
#print axioms Manin.unitary_four_way_square_l2_lower
#check Manin.unitary_four_way_l2_le_max
#print axioms Manin.unitary_four_way_l2_le_max
#check Manin.unitary_four_way_bad_pair_trigger
#print axioms Manin.unitary_four_way_bad_pair_trigger
#check Manin.unitary_reduction_mass_le_card
#print axioms Manin.unitary_reduction_mass_le_card
#check Manin.unitary_reduction_translate_mass
#print axioms Manin.unitary_reduction_translate_mass
#check Manin.unitary_bg_reduction_large
#print axioms Manin.unitary_bg_reduction_large
#check Manin.unitary_bg_bad_inverse_square
#print axioms Manin.unitary_bg_bad_inverse_square
#check Manin.unitary_bg_numeric_impossible
#print axioms Manin.unitary_bg_numeric_impossible
#check Manin.unitary_bg_contradiction
#print axioms Manin.unitary_bg_contradiction
#check Manin.unitary_dyadic_pair_of_bg
#print axioms Manin.unitary_dyadic_pair_of_bg
#check Manin.unitary_square_image_half
#print axioms Manin.unitary_square_image_half
#check Manin.unitary_finite_field_square_image_half
#print axioms Manin.unitary_finite_field_square_image_half
#check Manin.unitary_nontrivial_add_character_scaling_injective
#print axioms Manin.unitary_nontrivial_add_character_scaling_injective
#check Manin.unitary_finite_field_character_orbit_half
#print axioms Manin.unitary_finite_field_character_orbit_half
#check Manin.unitary_root_weights_card_le_dimension
#print axioms Manin.unitary_root_weights_card_le_dimension
#check Manin.unitary_root_orbit_dimension_bound
#print axioms Manin.unitary_root_orbit_dimension_bound
#check Manin.unitary_square_scaling_orbit_card
#print axioms Manin.unitary_square_scaling_orbit_card
#check Manin.unitary_irrep_dimension_of_root_detection
#print axioms Manin.unitary_irrep_dimension_of_root_detection
#check Manin.unitary_finite_field_root_dimension
#print axioms Manin.unitary_finite_field_root_dimension
#check Manin.unitary_two_root_weights_independent
#print axioms Manin.unitary_two_root_weights_independent
#check Manin.unitary_joint_eigenvectors_linearIndependent
#print axioms Manin.unitary_joint_eigenvectors_linearIndependent
#check Manin.unitary_mul_character_scaling_injective
#print axioms Manin.unitary_mul_character_scaling_injective
#check Manin.unitary_mul_character_square_orbit_half
#print axioms Manin.unitary_mul_character_square_orbit_half
#check Manin.unitary_mul_character_root_dimension
#print axioms Manin.unitary_mul_character_root_dimension
#check Manin.unitary_root_trivial_on_normal_closure
#print axioms Manin.unitary_root_trivial_on_normal_closure
#check Manin.unitary_root_detected_of_nontrivial_normal_action
#print axioms Manin.unitary_root_detected_of_nontrivial_normal_action
#check Manin.unitary_nontrivial_weight_of_eigenbasis
#print axioms Manin.unitary_nontrivial_weight_of_eigenbasis
#check Manin.unitary_eigenbasis_weight_character_law
#print axioms Manin.unitary_eigenbasis_weight_character_law
#check Manin.unitary_nontrivial_character_of_eigenbasis
#print axioms Manin.unitary_nontrivial_character_of_eigenbasis
#check Manin.unitary_projection_left_convolution
#print axioms Manin.unitary_projection_left_convolution
#check Manin.unitary_projection_right_invariant
#print axioms Manin.unitary_projection_right_invariant
#check Manin.unitary_projection_idempotent
#print axioms Manin.unitary_projection_idempotent
#check Manin.unitary_projection_complement_kernel
#print axioms Manin.unitary_projection_complement_kernel
#check Manin.unitary_projection_inner_identity
#print axioms Manin.unitary_projection_inner_identity
#check Manin.unitary_projection_complement_l2_le
#print axioms Manin.unitary_projection_complement_l2_le
#check Manin.unitary_projection_right_translate
#print axioms Manin.unitary_projection_right_translate
#check Manin.unitary_projection_kernel_right_stable
#print axioms Manin.unitary_projection_kernel_right_stable
#check Manin.unitary_convolution_right_form
#print axioms Manin.unitary_convolution_right_form
#check Manin.unitary_projection_right_convolution
#print axioms Manin.unitary_projection_right_convolution
#check Manin.unitary_convolution_pointwise_cs
#print axioms Manin.unitary_convolution_pointwise_cs
#check Manin.unitary_left_convolution_matrix_entry
#print axioms Manin.unitary_left_convolution_matrix_entry
#check Manin.unitary_left_convolution_hs_square
#print axioms Manin.unitary_left_convolution_hs_square
#check Manin.unitary_left_convolution_linear_hs_square
#print axioms Manin.unitary_left_convolution_linear_hs_square
#check Manin.unitary_hs_multiplicity_operator_bound
#print axioms Manin.unitary_hs_multiplicity_operator_bound
#check Manin.unitary_triple_of_spectral_l2
#print axioms Manin.unitary_triple_of_spectral_l2
#check Manin.unitary_spectral_l2_of_hs_multiplicity
#print axioms Manin.unitary_spectral_l2_of_hs_multiplicity
#check Manin.unitary_triple_of_hs_multiplicity
#print axioms Manin.unitary_triple_of_hs_multiplicity
#check Manin.unitary_dyadic_triple_of_multiplicity
#print axioms Manin.unitary_dyadic_triple_of_multiplicity
#check Manin.unitary_commuting_eigenspace_stable
#print axioms Manin.unitary_commuting_eigenspace_stable
#check Manin.unitary_commuting_eigenspace_finrank_lower
#print axioms Manin.unitary_commuting_eigenspace_finrank_lower
#check Manin.unitary_diagonal_eigen_square_le_trace
#print axioms Manin.unitary_diagonal_eigen_square_le_trace
#check Manin.unitary_diagonal_hs_operator_square
#print axioms Manin.unitary_diagonal_hs_operator_square
#check Manin.unitary_selfadjoint_eigenbasis_hs_operator_square
#print axioms Manin.unitary_selfadjoint_eigenbasis_hs_operator_square
#check Manin.unitary_left_convolution_adjoint_sum
#print axioms Manin.unitary_left_convolution_adjoint_sum
#check Manin.unitary_left_convolution_gram_symmetric
#print axioms Manin.unitary_left_convolution_gram_symmetric
#check Manin.unitary_left_convolution_gram_nonneg
#print axioms Manin.unitary_left_convolution_gram_nonneg
#check Manin.unitary_left_convolution_gram_trace
#print axioms Manin.unitary_left_convolution_gram_trace
#check Manin.unitary_gram_linear_pointmass_trace
#print axioms Manin.unitary_gram_linear_pointmass_trace
#check Manin.unitary_trace_eq_basis_diagonal
#print axioms Manin.unitary_trace_eq_basis_diagonal
#check Manin.unitary_trace_eq_eigenvalue_sum
#print axioms Manin.unitary_trace_eq_eigenvalue_sum
#check Manin.unitary_gram_linear_trace
#print axioms Manin.unitary_gram_linear_trace
#check Manin.unitary_gram_eigenbasis_trace
#print axioms Manin.unitary_gram_eigenbasis_trace
#check Manin.unitary_positive_eigen_le_trace
#print axioms Manin.unitary_positive_eigen_le_trace
#check Manin.unitary_positive_diagonal_trace_operator_square
#print axioms Manin.unitary_positive_diagonal_trace_operator_square
#check Manin.unitary_positive_diagonal_trace_operator_square_on
#print axioms Manin.unitary_positive_diagonal_trace_operator_square_on
#check Manin.unitary_left_convolution_square_of_gram_eigenbasis
#print axioms Manin.unitary_left_convolution_square_of_gram_eigenbasis
#check Manin.unitary_euclidean_orthonormal_parseval
#print axioms Manin.unitary_euclidean_orthonormal_parseval
#check Manin.unitary_euclidean_orthonormal_eigen_quadratic
#print axioms Manin.unitary_euclidean_orthonormal_eigen_quadratic
#check Manin.unitary_euclidean_orthonormal_eigen_bound_on
#print axioms Manin.unitary_euclidean_orthonormal_eigen_bound_on
#check Manin.unitary_gram_euclidean_quadratic
#print axioms Manin.unitary_gram_euclidean_quadratic
#check Manin.unitary_gram_euclidean_trace
#print axioms Manin.unitary_gram_euclidean_trace
#check Manin.unitary_gram_euclidean_eigen_nonneg
#print axioms Manin.unitary_gram_euclidean_eigen_nonneg
#check Manin.unitary_left_convolution_square_of_orthonormal_gram
#print axioms Manin.unitary_left_convolution_square_of_orthonormal_gram
#check Manin.unitaryLeftConvolutionLinear
#check Manin.unitaryGramLinear
#check Manin.unitaryGramEuclidean
#check Manin.unitary_finite_action_operator_order
#print axioms Manin.unitary_finite_action_operator_order
#check Manin.unitary_abelian_action_operators_commute
#print axioms Manin.unitary_abelian_action_operators_commute
#check Manin.unitary_finite_order_operator_semisimple
#print axioms Manin.unitary_finite_order_operator_semisimple
#check Manin.unitary_finite_action_operators_semisimple
#print axioms Manin.unitary_finite_action_operators_semisimple
#check Manin.unitary_finite_abelian_joint_eigenspaces_span
#print axioms Manin.unitary_finite_abelian_joint_eigenspaces_span
#check Manin.unitary_finite_abelian_nontrivial_joint_weight
#print axioms Manin.unitary_finite_abelian_nontrivial_joint_weight
#check Manin.unitary_finite_abelian_nontrivial_character
#print axioms Manin.unitary_finite_abelian_nontrivial_character
#check Manin.unitary_kernel_coeff_zero_of_projector_eigenbasis
#print axioms Manin.unitary_kernel_coeff_zero_of_projector_eigenbasis
#check Manin.unitary_joint_orthonormal_eigenbasis
#print axioms Manin.unitary_joint_orthonormal_eigenbasis
#check Manin.unitary_gram_basis_adapted_to_kernel
#print axioms Manin.unitary_gram_basis_adapted_to_kernel
#check Manin.unitary_complex_left_commutes_right_regular
#print axioms Manin.unitary_complex_left_commutes_right_regular
#check Manin.unitary_complex_projection_right_regular
#print axioms Manin.unitary_complex_projection_right_regular
#check Manin.unitary_complex_projection_kernel_right_stable
#print axioms Manin.unitary_complex_projection_kernel_right_stable
#check Manin.unitary_complex_left_linear_commutes_right_regular
#print axioms Manin.unitary_complex_left_linear_commutes_right_regular
#check Manin.unitary_complex_gram_commutes_right_regular
#print axioms Manin.unitary_complex_gram_commutes_right_regular
#check Manin.unitary_complex_gram_eigenspace_right_stable
#print axioms Manin.unitary_complex_gram_eigenspace_right_stable
#check Manin.unitary_complex_gram_kernel_eigenspace_right_stable
#print axioms Manin.unitary_complex_gram_kernel_eigenspace_right_stable
#check Manin.unitary_complex_left_of_real
#print axioms Manin.unitary_complex_left_of_real
#check Manin.unitary_complex_gram_of_real
#print axioms Manin.unitary_complex_gram_of_real
#check Manin.unitary_complex_projection_of_real
#print axioms Manin.unitary_complex_projection_of_real
#check Manin.unitary_complex_function_decompose
#print axioms Manin.unitary_complex_function_decompose
#check Manin.unitary_complex_gram_decompose
#print axioms Manin.unitary_complex_gram_decompose
#check Manin.unitary_complex_projection_decompose
#print axioms Manin.unitary_complex_projection_decompose
#check Manin.unitary_real_gram_kernel_to_complex
#print axioms Manin.unitary_real_gram_kernel_to_complex
#check Manin.unitary_complex_gram_kernel_parts_real
#print axioms Manin.unitary_complex_gram_kernel_parts_real
#check Manin.unitary_gram_kernel_real_complex_finrank
#print axioms Manin.unitary_gram_kernel_real_complex_finrank
#check Manin.unitary_complex_gram_kernel_eigenspace_finrank_lower
#print axioms Manin.unitary_complex_gram_kernel_eigenspace_finrank_lower
#check Manin.unitary_semisimple_submodule_finrank_lower
#print axioms Manin.unitary_semisimple_submodule_finrank_lower
#check Manin.unitary_finite_group_module_finrank_lower
#print axioms Manin.unitary_finite_group_module_finrank_lower
#check Manin.unitary_group_stable_algebra_stable
#print axioms Manin.unitary_group_stable_algebra_stable
#check Manin.unitary_finite_group_stable_finrank_lower
#print axioms Manin.unitary_finite_group_stable_finrank_lower
#check Manin.unitary_real_gram_kernel_finrank_lower_of_simple
#print axioms Manin.unitary_real_gram_kernel_finrank_lower_of_simple
#check Manin.unitary_diagonal_eigenspace_finrank_le_card
#print axioms Manin.unitary_diagonal_eigenspace_finrank_le_card
#check Manin.unitary_gram_function_basis_eigen
#print axioms Manin.unitary_gram_function_basis_eigen
#check Manin.unitary_gram_active_index_multiplicity
#print axioms Manin.unitary_gram_active_index_multiplicity
#check Manin.unitary_left_convolution_square_of_simple_kernel
#print axioms Manin.unitary_left_convolution_square_of_simple_kernel
#check Manin.unitary_kernel_nontrivial_right_regular
#print axioms Manin.unitary_kernel_nontrivial_right_regular
#check Manin.unitary_root_irrep_dimension_of_torus_action
#print axioms Manin.unitary_root_irrep_dimension_of_torus_action
#check Manin.unitary_kernel_root_detected
#print axioms Manin.unitary_kernel_root_detected
#check Manin.unitary_kernel_irrep_dimension_of_split_roots
#print axioms Manin.unitary_kernel_irrep_dimension_of_split_roots
#check Manin.unitary_right_regular_subspace_action
#print axioms Manin.unitary_right_regular_subspace_action
#check Manin.unitary_simple_kernel_dimension_of_split_roots
#print axioms Manin.unitary_simple_kernel_dimension_of_split_roots
#check Manin.unitary_kernel_simple_min_dimension_of_split_roots
#print axioms Manin.unitary_kernel_simple_min_dimension_of_split_roots
#check Manin.unitary_hecke_chart_sobolev
#print axioms Manin.unitary_hecke_chart_sobolev
#check Manin.unitary_hecke_chart_application_uniform
#print axioms Manin.unitary_hecke_chart_application_uniform
#check Manin.unitary_hecke_chart_application
#print axioms Manin.unitary_hecke_chart_application
#check Manin.unitary_whole_pole_local_model
#print axioms Manin.unitary_whole_pole_local_model
#check Manin.unitary_whole_pole_class_data
#print axioms Manin.unitary_whole_pole_class_data
#check Manin.unitary_hecke_bump_derivatives
#print axioms Manin.unitary_hecke_bump_derivatives
#check Manin.unitary_hecke_cusp_application_uniform
#print axioms Manin.unitary_hecke_cusp_application_uniform
#check Manin.unitary_hecke_cusp_application
#print axioms Manin.unitary_hecke_cusp_application
#check Manin.unitary_whole_block_history_line
#print axioms Manin.unitary_whole_block_history_line
#check Manin.unitary_whole_block_application
#print axioms Manin.unitary_whole_block_application
#check Manin.unitary_hecke_contact_transitive
#print axioms Manin.unitary_hecke_contact_transitive
#check Manin.unitary_hecke_contact_average
#print axioms Manin.unitary_hecke_contact_average
#check Manin.unitary_hecke_last_contact
#print axioms Manin.unitary_hecke_last_contact
#check Manin.unitary_hecke_contact_torus_fix
#print axioms Manin.unitary_hecke_contact_torus_fix
#check Manin.unitary_hecke_recorded_contact
#print axioms Manin.unitary_hecke_recorded_contact
#check Manin.unitary_whole_end_basis_repr
#print axioms Manin.unitary_whole_end_basis_repr
#check Manin.unitary_whole_matrix_bound_mul
#print axioms Manin.unitary_whole_matrix_bound_mul
#check Manin.unitary_whole_ratio_matrix_bound
#print axioms Manin.unitary_whole_ratio_matrix_bound
#check Manin.unitary_whole_generator_uniform
#print axioms Manin.unitary_whole_generator_uniform
#check Manin.unitary_whole_stable_generator_wedge
#print axioms Manin.unitary_whole_stable_generator_wedge
#check Manin.unitary_whole_cleared_coordinate_mem
#print axioms Manin.unitary_whole_cleared_coordinate_mem
#check Manin.unitary_whole_wedge_norm_separation
#print axioms Manin.unitary_whole_wedge_norm_separation
#check Manin.unitary_whole_inverse_insertion_norm
#print axioms Manin.unitary_whole_inverse_insertion_norm
#check Manin.unitary_contact_double_weights
#print axioms Manin.unitary_contact_double_weights
#check Manin.unitary_hecke_grouped_contact_mean
#print axioms Manin.unitary_hecke_grouped_contact_mean
#check Manin.unitary_hecke_grouped_record_mean
#print axioms Manin.unitary_hecke_grouped_record_mean
#check Manin.unitary_hecke_grouped_record_bound
#print axioms Manin.unitary_hecke_grouped_record_bound
#check Manin.unitary_hecke_grouped_admissible
#print axioms Manin.unitary_hecke_grouped_admissible
#check Manin.unitary_whole_prime_coset_law
#print axioms Manin.unitary_whole_prime_coset_law
#check Manin.unitary_whole_prime_coset_test
#print axioms Manin.unitary_whole_prime_coset_test
#check Manin.unitary_whole_layer_split
#print axioms Manin.unitary_whole_layer_split
#check Manin.unitary_whole_slot_factorization
#print axioms Manin.unitary_whole_slot_factorization
#check Manin.unitary_whole_product_slot_law
#print axioms Manin.unitary_whole_product_slot_law
#check Manin.unitary_whole_product_slot_geometry
#print axioms Manin.unitary_whole_product_slot_geometry
#check Manin.unitary_whole_wedge_pole_class_data
#print axioms Manin.unitary_whole_wedge_pole_class_data
#check Manin.unitary_whole_block_wedge_pole_history_line
#print axioms Manin.unitary_whole_block_wedge_pole_history_line
#check Manin.unitary_whole_block_wedge_pole_application
#print axioms Manin.unitary_whole_block_wedge_pole_application
#check Manin.unitary_grouped_representative
#print axioms Manin.unitary_grouped_representative
#check Manin.unitary_grouped_contact_mean
#print axioms Manin.unitary_grouped_contact_mean
#check Manin.unitary_grouped_hecke_sup
#print axioms Manin.unitary_grouped_hecke_sup
#check Manin.unitary_grouped_cutoff_denominator
#print axioms Manin.unitary_grouped_cutoff_denominator
#check Manin.unitary_grouped_whole_block
#print axioms Manin.unitary_grouped_whole_block
#check Manin.unitary_grouped_contact_cutoff
#print axioms Manin.unitary_grouped_contact_cutoff
#check Manin.unitary_hecke_recorded_sup_empty
#print axioms Manin.unitary_hecke_recorded_sup_empty
#check Manin.unitary_hecke_recorded_sup
#print axioms Manin.unitary_hecke_recorded_sup
#check Manin.unitary_hecke_recorded_bounds
#print axioms Manin.unitary_hecke_recorded_bounds
