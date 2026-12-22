"""Regression checks for the two trace arguments and the size thresholds.

Run after check.sh --record. Inspect.lean displays the hypotheses. Reachability
here checks which proofs the endpoints actually use, not the validity of any
explicit external input.
"""
from pathlib import Path

base = Path(__file__).resolve().parents[1]
index = (base / "Theorems.tsv").read_text().splitlines()[1:]
names = [row.split("\t")[2] for row in index]
rows = (base / "verification/dependencies.tsv").read_text().splitlines()[1:]
for i in (2, 3, 4, 5):
    rows.extend((base / f"verification/dependencies-{i}.tsv").read_text().splitlines()[1:])
prefix = "QuadraticTwists."


def qualified(field):
    return {prefix + x for x in field.split()}


graph = {}
for row in rows:
    name, direct, closure, definitions = row.split("\t")
    if name in graph:
        raise ValueError(f"Duplicate entry {name}")
    graph[name] = qualified(closure), qualified(definitions)
    if not qualified(direct) <= graph[name][0]:
        raise ValueError(f"Missing direct dependency in {name}")
if list(graph) != names:
    raise ValueError("Regenerate the proof inventory and dependency report together")

old_routes = {
    "Arithmetic.Reduction.Separated", "Arithmetic.MixedReduction.Separated",
    "Arithmetic.TraceError.SquareConstruction", "Arithmetic.TraceError.MixedConstruction",
    "Arithmetic.Reduction.Stationary", "Arithmetic.MixedReduction.Stationary",
}


def check(endpoint, required, *, smoothing=False):
    proofs, definitions = graph[prefix + endpoint]
    missing = {prefix + dep for dep in required} - proofs
    stale = {prefix + dep for dep in old_routes} & definitions
    if missing or stale:
        raise ValueError(f"{endpoint} missing {missing} or retained {stale}")
    if (prefix + "Arithmetic.Sieve.Smoothing" in definitions) != smoothing:
        raise ValueError(f"Unexpected smoothing dependency status for {endpoint}")
    print(f"{endpoint} checked with {len(proofs)} public proof dependencies")


lattice = ["Lattice.differencing", "Lattice.firstDerivative"]
trace = lattice + [
    "Scaled.reindex", "Scaled.atom_bound", "MobiusBox.dual_bound", "Scaled.absorb",
    "Arithmetic.Cost.divisorBound", "Arithmetic.StationaryPhase.expansion",
]
check("Lattice.lemma_3_1", lattice)
check("Scaled.lemma_7_1", ["Scaled.primary", "Poisson.full_separation"])
check("Arithmetic.TraceBounds.equation_2_1", trace + [
    "Scaled.primary", "Arithmetic.DualFinal.square_main",
])
check("Arithmetic.TraceBounds.equation_2_4", trace + [
    "Scaled.mixed_factors", "Arithmetic.DualFinal.mixed_main", "Arithmetic.classification",
])
sieve = "Arithmetic.Sieve."
checked = ["Arithmetic.TraceBounds.equation_2_1", sieve + "sharp_insertion"]
check(sieve + "harmonic_nonvanishing", checked + [sieve + "sharp_second_mean"])
tested = checked + [sieve + "local_second", "Arithmetic.Transfer.clip_limit",
                    "Arithmetic.Transfer.approximation", sieve + "clipped_moments"]
check(sieve + "both_nonzero", tested)
check(sieve + "sharp_density_from_formulas", tested + [
    sieve + "clip_leakage", "Arithmetic.Transfer.from_formulas",
])
check(sieve + "sharp_quarter", tested + [sieve + "sharp_density"])
check(sieve + "density_of_harmonic_smoothing", tested + [sieve + "clip_domination"],
      smoothing=True)
check("Arithmetic.Joint.pair_of_cross_estimates", tested + [sieve + "projection_remainder"])

# The exact size bound uses the smoothing interface internally. Check the
# actual estimates, not just the conditional implication above.
transfer = "Arithmetic.Transfer."
typical = [
    "Typical.quadrature", "Typical.inversion", "Typical.compare_profile",
    "Typical.compare_prime", "Typical.model_moment", "Typical.product_bound", "Typical.estimates",
]
cost = [
    sieve + "taper_cost_raw", sieve + "profile_insertion_normalized",
    sieve + "boundary_ratio", "Squarefree.logEnergy_le",
]
smooth = typical + cost + [sieve + "harmonic_smoothing"]
check(sieve + "lemma_10_1", typical)
check(sieve + "density_from_formulas", tested + smooth + [transfer + "from_formulas"],
      smoothing=True)
check(sieve + "quarter", tested + smooth + [sieve + "density"], smoothing=True)
check(transfer + "lemma_11_1", [transfer + name for name in
                               ("local_product", "euler_squared", "euler_part", "lemma11_1")])
check(sieve + "continuous_moments", [
    sieve + "local_second", sieve + "approx_centered", transfer + "harmonic_vertical",
    transfer + "satoTate_ortho",
])
local = [transfer + name for name in (
    "from_formulas", "satoTate_ortho", "cheb_noAtoms", "cheb_openPos", "vertical_trace",
    "harmonic_vertical", "ordinary_vertical", "continuous_trace", "local_result",
    "continuity_set", "box_frontier", "box_positive", "approximate_clip", "natural_test",
)]
check(sieve + "local_from_formulas", smooth + local + [
    sieve + "local_second", sieve + "missed_absolute", sieve + "test_tangent",
], smoothing=True)
check("Arithmetic.Joint.pair_size_of_cross_estimates", tested + smooth + [
    sieve + "clipped_miss", sieve + "projection_remainder", "PairData.joint_size",
], smoothing=True)

# The off-diagonal mollifier is proved by finite replacements. Neither
# the two-variable coefficient identification nor its convergence is assumed.
mixed = [
    "Arithmetic.TraceBounds.equation_2_4", "Arithmetic.MixedInput.periodic_davenport",
    "Arithmetic.MixedInput.signed_estimates", "Arithmetic.MixedInput.inverse_limit",
    "Arithmetic.MixedInput.positive_value", "MixedSeries.sieve_step", "MixedSeries.undo_den",
    "MixedSeries.patch_bound", "MixedSeries.budget_bound", "MixedSeries.evolve_end",
    "MixedSeries.square_main", sieve + "mixed_fixed_identity", sieve + "cross_profile",
    sieve + "mixed_insertion",
]
check(sieve + "mixed_means", mixed)
check(sieve + "proposition_12_1", mixed + [
    sieve + "mixed_means", sieve + "continuous_moments", sieve + "continuous_mixed",
])
joint = "Arithmetic.Joint."
detectors = [
    joint + "detector_mean_uniform", joint + "detector_gram", joint + "detector_second_bound",
    joint + "scaled_uniform", joint + "window_parts", joint + "window_inv",
    joint + "tri_limit", joint + "detector_products", "Arithmetic.MixedCharacter.chebyshev_bound",
    "Arithmetic.MixedCharacter.mangoldt_bound", "Arithmetic.MixedCharacter.remove_powers",
]
check(joint + "detector_limits", detectors + [joint + "test_continuous"])
check(joint + "pair_from_formulas", mixed + smooth + detectors + [
    sieve + "mixed_means", sieve + "clipped_mixed_on", joint + "test_limit",
    joint + "high_transfer", joint + "project_harmonic", joint + "both_probabilities",
    "PairData.joint_size", transfer + "from_formulas",
], smoothing=True)
check(joint + "nonconstant_correlation", [
    sieve + "moving_uniform", joint + "coefficient_zero", joint + "compare_square", joint + "active_mass",
])
check(joint + "pair_of_finite_profiles", [
    joint + "correlations_of_energy", joint + "finite_to_energy", joint + "pair_of_detector_bounds",
    sieve + "moving_uniform", joint + "compare_square",
], smoothing=True)
profiles = [
    joint + "divisor_product", joint + "divisor_term", joint + "coefficient_formula",
    joint + "harmonic_shift", joint + "one_detector", joint + "two_detector",
    "Detection.prime_profile", "Detection.semiprime_profile",
    sieve + "lower_normalizer_excluding", "Arithmetic.HarmonicBox.estimate_exact",
    joint + "finite_profile", joint + "detector_correlations", sieve + "moving_uniform",
]
check(joint + "correlation_limits", profiles + [joint + "test_continuous", joint + "v_bounded"])
check(joint + "pair_of_powers", profiles + [joint + "pair_of_detector_bounds"], smoothing=True)

prime_moment = joint + "PrimeMoment."
third = joint + "Third."
even_moments = [prime_moment + name for name in (
    "insert_bound", "return_bound", "advance", "propagation", "tested", "span_limit",
    "even_high", "short_window",
)]
semiprimes = [third + name for name in (
    "mix_high", "product66", "product124", "add_bound", "triangle", "decompose",
    "diag_le", "diag_bound", "separated_left", "separated_right", "triangle_left", "triangle_right",
    "lower_mass", "upper_mass", "lower_shift", "upper_shift", "combined",
)]
check(prime_moment + "prime_fourth", even_moments + [joint + "self_windows"])
check(joint + "semiprime_third", even_moments + semiprimes + [prime_moment + "affine_high"])
check(joint + "theorem_1_1", mixed + smooth + profiles + even_moments + semiprimes + [
    prime_moment + "prime_fourth", joint + "semiprime_third", joint + "pair_of_powers",
    joint + "both_probabilities", transfer + "from_formulas", "PairData.joint_size",
], smoothing=True)

short = joint + "ShortGaussian."
walks = [prime_moment + name for name in (
    "commute", "load_mul", "next_control", "mixed_control", "unit_error",
    "cap_bound", "contraction_limit", "wick_limit",
)]
short_inputs = walks + [prime_moment + name for name in (
    "propagate_pair", "pair_tested", "local_wick", "continuous_wick",
)] + [short + name for name in (
    "strip_log", "signed_bound", "ratio_limit", "reciprocal_limit", "self_limit",
    "cross_limit", "rows", "moments",
)] + [
    joint + "test_continuous", "Typical.reciprocals",
    "Arithmetic.MixedCharacter.mangoldt_bound", "Arithmetic.MixedCharacter.remove_powers",
]
check(prime_moment + "wick_limit", walks[:-1])
check(short + "polynomial", short_inputs)
check(short + "rectangles", short_inputs + ["Gaussian.Mixed.positive"])

linear_gauss = joint + "LinearGaussian."
linear_steps = [linear_gauss + name for name in (
    "peel", "band", "marked_bound", "marked_card", "detector_bound", "principal_bound",
    "Reach.up", "Reach.down", "weighted_step", "raise_power", "expansion",
    "normalizer_control", "base_approx", "short_lengths", "error_decay",
)] + [
    "Detection.remove", "Detection.transform", joint + "box_coefficient",
    sieve + "moving_uniform", "Gaussian.boundary_decay", short + "rows",
    prime_moment + "wick_limit",
]
check(linear_gauss + "linear_test", linear_steps)
linear_tests = linear_steps + [
    linear_gauss + "linear_test", linear_gauss + "linear_moments",
    joint + "test_continuous", sieve + "continuous_moments", joint + "product_bounded",
]
check(linear_gauss + "linear_polynomial", linear_tests)
check(linear_gauss + "linear_rectangles", linear_tests + [
    linear_gauss + "square_continuous", short + "moments", "Gaussian.Mixed.signed",
])

quad = joint + "WalkTrace."
inserted = [quad + name for name in (
    "expand_up", "expand_down", "step_weight", "act_weight", "pair_weight",
    "applied_bound", "radius_le", "insert_mean", "replace_trace", "regroup_form",
    "vanish_form", "normalize_error",
)] + [
    "Arithmetic.Cost.grouped_bound", "Arithmetic.Cost.divisorBound", sieve + "sharp_growth",
    sieve + "hecke_regroup", linear_gauss + "short_lengths",
]
same = inserted + [quad + "applied_square", quad + "square_identity", "Arithmetic.TraceBounds.equation_2_1"]
different = inserted + [quad + "applied_mixed", quad + "mixed_identity", "Arithmetic.TraceBounds.equation_2_4"]
check(quad + "square_remainder", same)
check(quad + "mixed_remainder", different)
check(quad + "square_rectangles", same + [
    quad + "square_remainder", quad + "square_tests", quad + "stable_sum", sieve + "local_second",
    linear_gauss + "square_continuous", "Gaussian.Mixed.positive",
])
check(quad + "mixed_rectangles", same + different + [
    quad + "square_tests", quad + "mixed_tests", quad + "stable_sum",
    quad + "mixed_continuous", sieve + "mixed_means", "Gaussian.Mixed.signed",
])
check(quad + "comparisons_iff_units", [quad + name for name in (
    "square_shift", "act_shift", "applied_shift", "main_shift", "offset_eval",
    "slope_zero", "slope_zero_limit", "stable_iff_unit", "mixed_applied_shift",
    "mixed_main_shift", "mixed_stable_iff_unit",
)] + [sieve + "crossCoeff_coprime", sieve + "lower_normalizer_excluding",
      sieve + "SharpDiagonal.diag_eq_kernel", "Squarefree.quadratic"])

offset = joint + "Offset."
offset_route = [offset + name for name in (
    "tensor_identity", "entries", "hit_factors", "slope_factors", "volume_one",
    "volume_mono", "form_bound", "original", "first_visit", "revisit", "marked_row",
    "budget_form", "push_control", "iterate_control", "walk_bound", "scalar_bound",
    "cost_decay",
)] + [sieve + "lower_normalizer_excluding", joint + "ShortGaussian.reciprocal_limit",
      "Squarefree.local_A", "Squarefree.congruence"]
check(offset + "decay", offset_route)
check(offset + "comparisons_iff", offset_route + [
    offset + "decay", offset + "stable_iff", quad + "stable_iff_unit",
    quad + "mixed_stable_iff_unit",
])

sharp_boundary = [offset + name for name in (
    "residual_initial", "residual_comm", "total_changed", "model_total", "model_abs",
    "clear_apply", "compressed", "freeze_form", "indices", "frozen_band", "freeze_error",
    "compare_form", "hit_return", "insert_vacuum", "error_step", "return_estimate",
    "band_bound", "scaled_bound", "scaled_error",
)] + [linear_gauss + "error_decay", linear_gauss + "normalizer_control"]
check(offset + "scaled_limit", sharp_boundary + [prime_moment + "wick_limit"])
check(offset + "square_iff_log", sharp_boundary + [
    offset + "scaled_limit", offset + "constant_comparison", offset + "offset_ratio",
    offset + "scalar_split", offset + "stable_iff", sieve + "constant_limit",
    sieve + "normalizers", prime_moment + "wick_limit",
])

log_route = [offset + name for name in (
    "derivative_block", "derivative_size", "derivative_first", "log_update", "num_at",
    "initial_log", "log_hit", "log_tensor", "fold_row", "fold_band", "patch_error",
    "edge_sum", "touched_bound", "untouched_bound", "log_compare", "log_step",
    "log_estimate", "loss_decay", "log_scalar_bound", "log_error", "log_zero_limit",
    "log_comparison", "square_iff_log", "constant_comparison", "square_stable",
)] + [prime_moment + "wick_limit", sieve + "normalizers", "Squarefree.local_D"]
check(offset + "comparisons_iff_mixed", log_route + [quad + "mixed_stable_iff_unit"])
square_route = log_route + same + [quad + "square_remainder", quad + "square_tests",
                                  linear_gauss + "square_continuous"]
check(offset + "square_polynomial", square_route + [offset + "square_basis"])
check(offset + "square_windows", square_route + [quad + "square_rectangles"])
check(offset + "signed_windows", square_route + [offset + "square_basis",
    linear_gauss + "linear_rectangles", linear_gauss + "linear_test"])

cross = joint + "Cross."
moving_signed = ["MixedSeries." + name for name in (
    "uniform_shift", "uniform_defect", "moving_omit", "moving_delete", "run_union",
    "run_error", "run_end", "uniform_blocks", "install_primes", "delete_primes",
    "budget_bound", "undo_den",
)]
cross_route = moving_signed + [cross + name for name in (
    "tensor_identity", "transport", "untouched", "remove_pow", "residual_initial",
    "residual_comm", "total_scale", "marked_row", "update_budget", "compare", "error_step",
    "walk_estimate", "decay", "main_bound", "leading_converges", "main_error",
)] + [prime_moment + "wick_limit", sieve + "MixedCorrection.act_cross",
      sieve + "cross_local", offset + "cost_decay"]
check(cross + "mixed_unit", cross_route)
both_products = cross_route + log_route + same + different + [
    cross + "mixed_unit", cross + "all_comparisons", offset + "comparisons_iff_mixed",
    quad + "mixed_tests", quad + "square_tests", quad + "mixed_continuous", sieve + "mixed_means",
]
check(cross + "mixed_polynomial", both_products)
check(cross + "mixed_windows", both_products + [quad + "mixed_rectangles", "Gaussian.Mixed.signed"])

intervals = joint + "Intervals."
interval_route = ["Gaussian." + name for name in (
    "bell_integrable", "normal_univ", "normal_open", "bounded_interval", "normal_truncate",
    "OpenLaw.open_pair", "OpenLaw.bounded", "tail_bound", "OpenLaw.positive",
    "OpenLaw.signed", "Tested.openLaw", "Tested.positive", "Tested.signed", "six_limits",
)]
check(intervals + "lemma_16_1", interval_route + [
    intervals + "plain", intervals + "linear", intervals + "squared", intervals + "mixed",
    short + "polynomial", short + "rectangles", linear_gauss + "linear_polynomial",
    offset + "signed_windows", offset + "square_polynomial", offset + "square_windows",
    cross + "mixed_polynomial", cross + "mixed_windows",
])

check(joint + "cubic_normalized", [
    joint + "combined_cubic", joint + "PrimeMoment.prime_fourth", joint + "Third.combined",
    "Arithmetic.Transfer.approximate_cube", "Arithmetic.Transfer.harmonic_vertical", "cube_five",
])
check(intervals + "conditional_window", [
    intervals + "lemma_16_1", intervals + "projection", intervals + "window_pair",
    intervals + "raw_window", "Gaussian.WindowData.moments", "Gaussian.WindowData.normalize",
    "Gaussian.WindowData.high_limit", "Gaussian.WickRows.signed", "Gaussian.WickRows.positive",
    "PairData.positive_threshold", "Components.cubic",
])

pure_route = [short + name for name in (
    "short_cost", "small_power", "propagate_detector", "small_first", "small_second",
    "square_with_powers", "tested_detector", "first_detector", "second_detector",
)] + [joint + name for name in (
    "detector_mean_uniform", "detector_gram_range", "DetectorIndex.sum_error", "scalar_limit",
    "PrimeMoment.propagate_pair", "PrimeMoment.wick_limit", "test_continuous",
)]
check(intervals + "pure_rows", pure_route)
check(intervals + "pure_window", [intervals + "pure_rows", "Gaussian.WindowData.first_limit",
    "Gaussian.WindowData.square_limit", "Gaussian.WindowData.product_limit"])
check(intervals + "reduced_window", [intervals + "conditional_window", intervals + "assemble",
    intervals + "pure_rows"])

correlation_route = [linear_gauss + name for name in (
    "short_band", "one_short_mark", "marks_active", "shifted_marks", "shifted_coefficient",
    "factor_decay", "sum_shift", "trace_cost", "mixed_base", "error_decay", "expansion",
    "shifted_test", "correlation_rows",
)] + ["Arithmetic.Sieve.shifted_large", "Arithmetic.Sieve.moving_large",
      joint + "detector_correlations", joint + "active_mass", offset + "square_basis"]
check(intervals + "four_rows", correlation_route)
check(intervals + "four_window", [intervals + "four_rows", intervals + "pure_rows",
    intervals + "lemma_16_1", "Gaussian.WindowData.product_limit"])
check(intervals + "window_of_components", [intervals + "four_rows", intervals + "reduced_window"])

majorant = joint + "Majorant."
check(intervals + "component_rows", [majorant + name for name in (
    "mix_high", "Upper.strict", "transfer_rows", "even_window", "prime_fourth", "affine_high",
    "product66", "product124", "add_bound", "neg_bound", "diag_bound", "triangle_left",
    "triangle_right", "separated_left", "separated_right", "lower_shift", "upper_mass",
    "lower_mass", "upper_shift", "combined",
)] + [short + "propagate_tiny", joint + "PrimeMoment.corrected_trace",
      joint + "PrimeMoment.return_bound", joint + "Third.decompose"])
check(intervals + "lemma_16_2_fixed", [intervals + "component_rows",
    intervals + "window_of_components", intervals + "window_pair", "Components.cubic"])
check(intervals + "joint_cutoff", [intervals + "lemma_16_2_fixed", "Gaussian.restrict_mass",
    "Gaussian.cutoff_limit", "PairData.positive_threshold"])

log_tilt = joint + "LogTilt."
check(log_tilt + "loglo", [log_tilt + name for name in (
    "degree_bounds", "degree_small", "lengths", "reciprocal_bounds", "prime_second",
    "taper_second", "mass_limit", "control", "mass_factor", "absorb", "weighted_bound",
    "smooth", "coordinate_eq", "raw_of_rare",
)] + ["Gaussian.Coordinate.control_low_rare", "Gaussian.Coordinate.control_low_smooth",
      "Gaussian.Coordinate.control_atypical", "Typical.model_moment", "Typical.compare_profile",
      "Typical.compare_prime", sieve + "taper_cost"])
check(intervals + "harmonic_rays", [intervals + "joint_cutoff", intervals + "ray_pass",
    log_tilt + "loglo", "Gaussian.loss_liminf", "Gaussian.normal_ray"])
check(log_tilt + "loghi", [log_tilt + name for name in (
    "local_average", "local_exp", "tilt_basis", "tilt_exp", "tilt_polynomial",
    "term_step", "walk_bound", "compare", "saving", "degree_margin", "first_error",
    "prime_cost", "combine", "upper", "control", "coordinate_eq",
)] + ["Gaussian.Coordinate.high_rare", "Arithmetic.FirstMoment.center_real", "Arithmetic.FirstMoment.uniform"])
check(intervals + "harmonic_windows", [intervals + "joint_cutoff", intervals + "window_pass",
    log_tilt + "loghi", log_tilt + "loglo", "Gaussian.loss_liminf", "Gaussian.normal_inset"])
check(intervals + "theorem_1_2", [intervals + name for name in (
    "window_laws", "ordinary_surplus", "harmonic_surplus", "cubeObs_eval", "cubeObs_cont",
    "harmonic_windows", "surplus_of_liminf",
)] + [transfer + name for name in (
    "basis_coords", "natural_test", "raw_test", "ordinary_vertical", "from_formulas",
    "local_result", "harmonic_vertical",
)])
check(log_tilt + "moving_comparison", [log_tilt + name for name in (
    "log_budget", "moving_factor", "excluded_reciprocals", "moving_cost", "half_range",
    "first_error_range", "combine_range", "moving_upper", "moving_loghi", "moving_mass",
    "moving_weighted", "moving_smooth", "moving_loglo", "rare_both", "test_rare",
)] + [transfer + "raw_test", transfer + "observable_bound", sieve + "taper_cost"])
check(log_tilt + "sharper_size", [log_tilt + name for name in (
    "moving_mass", "moving_weighted", "left_escape", "size_product", "size_smoothing",
    "normalized_sum",
)] + [sieve + name for name in ("test_tangent", "surplus_at", "approximable_at",
    "missed_absolute", "taper_cost")] + local, smoothing=True)
check(log_tilt + "upper_tail_from_formulas", [log_tilt + name for name in (
    "balance", "moving_variance", "moving_rows", "short_coordinate", "short_intervals",
    "moving_loghi", "normal_left", "below_surplus", "counting_below", "upper_tail",
    "tail_from_below", "normalized_sum",
)] + [joint + "PrimeMoment.continuous_wick", "Gaussian.OpenLaw.positive",
      transfer + "natural_test", transfer + "from_formulas"])
check(log_tilt + "theorem_18_1", [log_tilt + name for name in (
    "balanced_rows", "moving_band", "moving_base", "linear_mixed",
    "shifted_error", "shifted_vanish", "moving_identity", "moving_remainder",
    "ratio_bound", "moving_loss", "log_discrepancy", "slope_discrepancy",
    "index_stability", "sum_stability", "square_deviation", "padded_limit",
    "padded_mixed", "residual_intervals", "localized_moments", "window_inequality",
    "moving_comparison", "fixed_length", "interval_surplus", "counting_interval",
    "interval_laws", "upper_tail_from_formulas", "sharper_size",
)] + [joint + "Offset.return_estimate", joint + "Offset.log_estimate",
      transfer + "natural_test", transfer + "from_formulas"], smoothing=True)
fixed_list = "Arithmetic.FixedList."
for result in ("theorem_19_1_fixed", "theorem_19_1_growing"):
    check(fixed_list + result, [fixed_list + name for name in (
        "cross", "single_row", "event_leakage", "clipped_list", "transfer_lower", "list_lower",
    )] + [sieve + "mixed_means", sieve + "continuous_mixed", log_tilt + "size_smoothing",
          "Moments.Family.fixed_list_of_pairs", transfer + "from_formulas"], smoothing=True)
prime_span = joint + "PrimeSpan."
for result in ("theorem_19_2", "span_count"):
    check(prime_span + result, [prime_span + name for name in (
        "selected_eq", "bounded_loss", "prime_identity", "short_trace", "small_products",
        "ray_mass", "above",
    )] + ["Span." + name for name in (
        "Row.mass_codimension", "product_energy", "restricted_energy", "trace_energy",
    )] + [joint + "Intervals.harmonic_rays", "Arithmetic.Petersson.estimates"], smoothing=False)
check(prime_span + "linear_count", [prime_span + "selected_eq", prime_span + "above",
    joint + "Intervals.theorem_1_2", transfer + "dimension"], smoothing=False)
plus_space = "Arithmetic.PlusSpace."
check(plus_space + "corollary_1_3", [plus_space + "System." + name for name in (
    "totals", "encode_injective", "outside", "gap", "separated", "scale_sq", "cusp_success",
)] + ["Plus.coefficient", "Plus.unique_line", "Plus.full_space", joint + "theorem_1_1",
      transfer + "dimension", plus_space + "dimension_top"], smoothing=True)
check(joint + "lemma_14_1", [joint + name for name in (
    "detector_limits", "correlation_limits", "cubic_normalized",
)] + ["Projection.c_bounds"])
check(intervals + "lemma_16_2", [intervals + name for name in (
    "component_rows", "pure_rows", "four_rows", "projection", "lemma_16_1",
)] + ["Components.cubic", joint + "DetectorLength.pad_pos", joint + "DetectorLength.high"])
product = "Poisson.ProductPeriod."
check("Arithmetic.MixedTrace.from_retained", [product + x for x in (
    "wave_sum", "transform_stretch", "coeff_stretch", "charge_sum", "bound",
    "charge_covers", "uniform_sum",
)] + ["Arithmetic.MixedDiagonal.product_diagonal", "Arithmetic.MixedTrace.separate_split"])
check("Arithmetic.ProductTail.truncate", ["Arithmetic.ProductTail." + x for x in (
    "two_uniform", "guard", "mixed_envelope", "criterion", "empty_outside", "reduction",
)])
check("Arithmetic.ProductTail.pointwise", ["Arithmetic.ProductTail." + name for name in (
    "approximate", "truncate", "eliminate_modes", "mode_data", "inner_error",
    "exterior_mode", "regroup", "as_packet", "must_keep",
)] + ["Frequency.balanced", "Arithmetic.MixedTrace.from_retained"])
check("Arithmetic.ProductTail.mixed_trace", ["Arithmetic.ProductTail." + name for name in (
    "pointwise", "integral_bound", "count", "box_bound", "active_bound",
    "lift_geometry", "lift_candidate", "lift_ratio", "period_scale", "negligible_bound",
)] + ["Active.local_of_geometry", "Arithmetic.Cost.divisorBound", "Arithmetic.classification",
      "Arithmetic.MixedTrace.swap_error", "SaddleGeometry.large_delta", "SaddleGeometry.small_delta"])
check("Exceptions.Ratio.ratio_uniform", ["Exceptions.Ratio." + name for name in (
    "ratio_bound", "primitive_second", "ratio_gronwall", "eprod_logData", "factor_eq",
    "sum_log_primeFactors", "lfac2_bound", "changeLevel_primitive", "primitive_ne_one",
)] + ["Exceptions.zero_distance", "Exceptions.mixed_difference", "Exceptions.ratio",
      "Exceptions.radius_bounds", "Exceptions.radius_limit", "Exceptions.R_limit"])
check("Exceptions.Ratio.ratio_all", ["Exceptions.Ratio." + name for name in (
    "ratio_bound", "primitive_second", "ratio_gronwall", "eprod_logData", "factor_eq",
)] + ["Exceptions.radius_limit", "Exceptions.R_limit"])
check("Exceptions.Ratio.ratio_majorant", ["Exceptions.Ratio." + name for name in (
    "ratio_all", "euler_compare", "elog_diff", "prime_sum", "pblock_recip", "weighted_sum",
    "min_le_log_diff", "log_one_sub_diff", "exp_I_sub_one", "cpow_diff", "LFunction_eq_exp",
)])
check("Exceptions.Ratio.primeFactors_euler", ["Exceptions.Ratio." + name for name in (
    "primeFactors_recip", "small_recip", "pblock_recip", "card_primeFactors_le", "below_fiber",
)])
check("Exceptions.Ratio.primeFactors_logrecip", ["Exceptions.Ratio." + name for name in (
    "small_logrecip", "pblock_logrecip", "pblock_log", "sum_log_primeFactors",
)])
check("Exceptions.Ratio.zeta_shift", ["Exceptions.Ratio." + name for name in (
    "zeta_line", "zeta_partial", "shift_point",
)])
check("Exceptions.Ratio.gprod_near_one", ["Exceptions.Ratio." + name for name in (
    "gloc_lip", "gnum_lip", "gnum_identity", "gnum_poly", "gnum_one", "list_bound2", "list_diff",
    "prod_sub_one_le", "cpow_near_one", "log_div_sq_le", "exp_sub_one_le_of_re",
)])
check("Exceptions.Ratio.gloc_bound", ["Exceptions.Ratio." + name for name in (
    "gnum_bound", "gnum_identity", "list_bound", "gterms_abs", "one_sub_small",
)])
check("Exceptions.Ratio.ram_near_one_split", ["Exceptions.Ratio." + name for name in (
    "ram_near_one", "prod_near", "mul_near", "cpow_near_one", "primeFactors_logrecip",
)])
check("Exceptions.Ratio.fD_near", ["Exceptions.Ratio." + name for name in (
    "fD_ratio", "sr_near", "sr_inv_near", "mono_sub_one_le",
)])
check("Exceptions.Ratio.ram_size", ["Exceptions.Ratio." + name for name in (
    "prod_near", "primeFactors_recip",
)])
check("Exceptions.Ratio.unram_size", ["Exceptions.Ratio." + name for name in (
    "gloc_bound", "prod_near",
)])
check("Exceptions.PairEuler.pair_euler", ["Exceptions.PairEuler." + name for name in (
    "gfun_mul", "gfun_local", "gfun_summable", "code_injective", "code_split", "pairF_mul",
)])
check("Exceptions.PairEuler.pair_factorization", ["Exceptions.PairEuler." + name for name in (
    "pair_euler", "pairF_twist", "pairD_summable", "hasProd_inv", "cpow_shift", "npow_sqf",
)])
check("Exceptions.PairEuler.gfac_types", [])
check("Exceptions.PairEuler.local_entries", [])
check("Exceptions.PairEuler.local_entry_ram", [])
check("Exceptions.Laplace.laplace_recip", ["Exceptions.Laplace." + name for name in (
    "laplace_inversion", "lap_eq_fourier", "lap_integrable_line", "lap_continuous_line",
)])
check("Exceptions.Laplace.lap_decay", ["Exceptions.Laplace.lap_eq_fourier"])
check("Exceptions.PairEuler.listcross_factorization", ["Exceptions.PairEuler." + name for name in (
    "pair_factorization", "entries_bound",
)])
check("Exceptions.PairEuler.gzero", ["Exceptions.PairEuler." + name for name in (
    "gfac_types", "gloc_one",
)])
check("Exceptions.PairEuler.gratio_bounds", ["Exceptions.PairEuler.gzero", "Exceptions.PairEuler.gfac_types",
    "Exceptions.Ratio.ram_near_one_split", "Exceptions.Ratio.ram_size", "Exceptions.Ratio.gprod_near_one",
    "Exceptions.Ratio.unram_size", "Exceptions.Ratio.fB_near", "Exceptions.Ratio.fD_near"])
check("Exceptions.PairEuler.listcross_open", ["Exceptions.Laplace.laplace_inversion",
    "Exceptions.Laplace.lap_integrable_line", "Exceptions.PairEuler.pairF_summable",
    "Exceptions.PairEuler.pairD_summable", "Exceptions.PairEuler.pairF_twist"])
check("Exceptions.Ratio.zeta_pole_uniform", [])
check("Exceptions.Laplace.laplace_recip_sq", ["Exceptions.Laplace.laplace_recip"])
check("Exceptions.pairChar_conductor_prime", [])
check("Exceptions.pairChar_apply", [])
check("Exceptions.PairEuler.cross_bounds", ["Exceptions.PairEuler.gratio_bounds",
    "Exceptions.PairEuler.listcross_factorization"])
check("Exceptions.PairEuler.cross_integral", ["Exceptions.PairEuler.listcross_open",
    "Exceptions.PairEuler.cross_factor", "Exceptions.PairEuler.listcross_factorization"])
check("Exceptions.PairEuler.MovingPair.kernel_limit", ["Exceptions.Ratio.ratio_all",
    "Exceptions.Ratio.zeta_pole_uniform", "Exceptions.PairEuler.cross_bounds",
    "Exceptions.PairEuler.MovingPair.correction_limit"])
check("Exceptions.PairEuler.MovingPair.weighted_limit", ["Exceptions.PairEuler.cross_integral",
    "Exceptions.PairEuler.MovingPair.kernel_limit", "Exceptions.PairEuler.MovingPair.kernel_growth",
    "Exceptions.PairEuler.MovingPair.kernel_continuous", "Exceptions.Ratio.ratio_majorant",
    "Exceptions.Ratio.zeta_shift", "Exceptions.Laplace.lap_decay", "Exceptions.Laplace.laplace_recip_sq"])
check("Exceptions.PairEuler.MovingPair.weighted_uniform", ["Exceptions.PairEuler.MovingPair.width_bound",
    "Exceptions.PairEuler.MovingPair.weighted_limit", "Exceptions.PairEuler.MovingPair.weighted_polynomial"])
check("Arithmetic.Sieve.twist_main_limit", ["Arithmetic.Sieve.cross_mass",
    "Arithmetic.Sieve.twist_nonprincipal", "Arithmetic.MixedCharacter.primitive_unique",
    "Exceptions.PairEuler.MovingPair.main_limit", "Exceptions.PairEuler.MovingPair.restore",
    "Exceptions.PairEuler.MovingPair.weighted_polynomial", "Exceptions.product_range"])
check("Arithmetic.Sieve.CrossTransport.spectral_remainder", ["Arithmetic.Sieve.CrossTransport.split",
    "Arithmetic.Sieve.MixedTransport.entry_eq", "Arithmetic.Sieve.profile_error_limit",
    "Arithmetic.Sieve.profileSeq_growth", "Arithmetic.ProductTail.mixed_trace"])
check("Arithmetic.Sieve.CrossTransport.nonconstant", ["Arithmetic.Sieve.CrossTransport.spectral_remainder",
    "Arithmetic.Sieve.MixedCorrection.moving_expansion", "Arithmetic.Sieve.MixedCorrection.main_insert",
    "Arithmetic.Sieve.MixedCorrection.alpha_range"])
check("Arithmetic.Sieve.CrossPad.common", ["Arithmetic.Sieve.cross_transform",
    "Arithmetic.Sieve.CrossPad.restricted", "Arithmetic.Sieve.CrossPad.coeff_off",
    "Arithmetic.Sieve.CrossPad.expansion"])
check("Arithmetic.Sieve.ordered_eq", ["Arithmetic.MixedCharacter.converges",
    "Arithmetic.Sieve.analytic_value", "Arithmetic.Sieve.twist_nonprincipal"])
check("Arithmetic.Sieve.CrossPad.listcross", ["Arithmetic.Sieve.CrossPad.polynomial_limit",
    "Arithmetic.Sieve.CrossPad.diagonal", "Arithmetic.Sieve.CrossPad.coeff_support",
    "Arithmetic.Sieve.CrossPad.tensor_eq", "Arithmetic.Sieve.CrossPad.common",
    "Arithmetic.Sieve.CrossPad.local_match", "Arithmetic.Sieve.ordered_eq",
    "Arithmetic.Sieve.CrossTransport.local_remainder", "Arithmetic.Sieve.twist_main_limit",
    "Exceptions.PairEuler.MovingPair.weighted_limit","Arithmetic.ProductTail.mixed_trace"])
check("Arithmetic.Sieve.CrossPad.sharp_uniform", ["Arithmetic.Sieve.CrossPad.unrestricted",
    "Arithmetic.Sieve.CrossPad.weighted_cs", "Arithmetic.Sieve.CrossPad.integral_taper",
    "Arithmetic.Sieve.taper_cost_raw", "Arithmetic.Sieve.local_second",
    "Arithmetic.Sieve.CrossPad.sharp_polynomial"])
rankprofile = "Arithmetic.Joint.LogTilt.RankProfile."
check(rankprofile + "single_regroup", [
    rankprofile + "prod_split", rankprofile + "pick_prod", rankprofile + "gate",
    rankprofile + "local_split", rankprofile + "flat_prod",
    rankprofile + "single_tensor"])
check(rankprofile + "first_coefficient_zero", [
    rankprofile + "mass_eval", rankprofile + "single_mass", rankprofile + "flat_prod",
    rankprofile + "single_tensor", rankprofile + "argument",
    rankprofile + "common_regular", rankprofile + "Atoms.Regular.fixed"])
check(rankprofile + "single_first", [
    rankprofile + "first_numerator", rankprofile + "gate_collapse", rankprofile + "gate_zero",
    rankprofile + "gateProd_deriv", rankprofile + "shifted_deriv", rankprofile + "shifted_zero",
    rankprofile + "single_gate_cond", rankprofile + "single_regroup",
    rankprofile + "single_coeff"])
check(rankprofile + "inner_shifted", [
    rankprofile + "inner_flip", rankprofile + "sum_flip", rankprofile + "prod_flip",
    rankprofile + "index_flip", rankprofile + "drop_flip",
    rankprofile + "profile_flip", rankprofile + "cut_flip_profile",
    rankprofile + "flipAt_involutive"])
check(rankprofile + "corr_le", [
    rankprofile + "mass_with_prime", rankprofile + "cut_flip_le",
    rankprofile + "weight_flip",
    rankprofile + "weight_nonneg", rankprofile + "cut_nonneg", rankprofile + "totalMass_inv"])
check(rankprofile + "share_tendsto", [
    rankprofile + "share_sum_le", rankprofile + "share_small", rankprofile + "share_large",
    rankprofile + "place_card_le", rankprofile + "place_two", rankprofile + "T_tendsto",
    rankprofile + "prime_regular", rankprofile + "Atoms.Regular.mass"])
check(rankprofile + "first_coefficient_one", [
    rankprofile + "first_split", rankprofile + "first_divided", rankprofile + "single_first",
    rankprofile + "inner_shifted", rankprofile + "inner_div", rankprofile + "source_one",
    rankprofile + "nested_limit", rankprofile + "corr_tendsto", rankprofile + "share_tendsto",
    rankprofile + "inner_uniform", rankprofile + "shift_integral", rankprofile + "test_bound",
    rankprofile + "corr_le_half", rankprofile + "common_regular", rankprofile + "prime_regular"])
check(rankprofile + "moment_tuples", [
    rankprofile + "coordLog_ix", rankprofile + "sum_pow_tuples", rankprofile + "place_pos"])
check(rankprofile + "moment_separable", [
    rankprofile + "alpha_sq", rankprofile + "tuple_local", rankprofile + "tensorG",
    rankprofile + "applyTo_transpose", "Arithmetic.Sieve.SharpDiagonal.num_univ",
    "Squarefree.separable"])
check(rankprofile + "localFactor_out", [rankprofile + "place_pos"])
check(rankprofile + "localFactor_in", [rankprofile + "place_sub_ne"])
check(rankprofile + "moment_exact", [
    rankprofile + "moment_tuples", rankprofile + "moment_separable",
    rankprofile + "localFactor_prod", rankprofile + "localFactor_out",
    rankprofile + "localFactor_in", rankprofile + "alpha_sq"])
check(rankprofile + "prime_power_limit", [
    rankprofile + "prime_regular", rankprofile + "Atoms.Regular.fixed"])
check(rankprofile + "sum_flipSet", [rankprofile + "flipSet_involutive", rankprofile + "flipSet_mem"])
check(rankprofile + "prod_flipSet", [rankprofile + "flipSet_mem", rankprofile + "flipSet_not_mem"])
check(rankprofile + "cut_flipSet_profile", [
    rankprofile + "log_index_flipSet", rankprofile + "index_flipSet",
    rankprofile + "one_le_prod_places", rankprofile + "index_pos", rankprofile + "place_pos"])
check(rankprofile + "gate_prod", [rankprofile + "prod_gate", rankprofile + "mem_support"])
check(rankprofile + "drop_flipSet", [
    rankprofile + "flipSet_mem", rankprofile + "flipSet_not_mem", rankprofile + "mem_support"])
check(rankprofile + "profile_flipSet", [
    rankprofile + "log_index_flipSet", rankprofile + "argument", rankprofile + "boxAt_J"])
check(rankprofile + "inner_shiftedSet", [
    rankprofile + "gate_prod", rankprofile + "sum_flipSet", rankprofile + "drop_flipSet",
    rankprofile + "profile_flipSet", rankprofile + "cut_flipSet_profile",
    rankprofile + "boxX_pos", rankprofile + "log_boxAt"])
check(rankprofile + "mass_meets_set", [
    rankprofile + "mass_with_prime", rankprofile + "weight_nonneg", rankprofile + "cut_nonneg"])
check(rankprofile + "inner_div_set", [rankprofile + "commonAtoms_eval"])
check(rankprofile + "corr_set_le", [
    rankprofile + "mass_meets_set", rankprofile + "totalMass_inv",
    rankprofile + "weight_nonneg", rankprofile + "cut_nonneg"])
check(rankprofile + "coordLog_le", [rankprofile + "log_boxAt", rankprofile + "T_positive"])
check(rankprofile + "share_pow_tendsto", [
    rankprofile + "share_tendsto", rankprofile + "coordLog_le",
    rankprofile + "coordLog_nonneg", rankprofile + "prime_w_eq"])
check(rankprofile + "prod_mult_pow", [rankprofile + "mem_support"])
check(rankprofile + "primeFactor_eq", [rankprofile + "prod_mult_pow"])
check(rankprofile + "moment_shifted", [
    rankprofile + "moment_exact", rankprofile + "inner_shiftedSet",
    rankprofile + "inner_div_set", rankprofile + "boxAt_J"])
check(rankprofile + "support_card_le", [rankprofile + "mult_sum", rankprofile + "mem_support"])
check(rankprofile + "moment_grouped", [
    rankprofile + "moment_shifted", rankprofile + "primeFactor_eq", rankprofile + "boxAt_J"])
check(rankprofile + "subset_pow", [
    rankprofile + "support_subset_of_mem", rankprofile + "mem_support_self"])
check(rankprofile + "regular_uniform_on", [
    rankprofile + "Atoms.bound", rankprofile + "Atoms.Regular.discrepancy"])
check(rankprofile + "prime_power_uniform", [
    rankprofile + "regular_uniform_on", rankprofile + "prime_regular"])
check(rankprofile + "antideriv_smooth", [rankprofile + "antideriv_hasDeriv"])
check(rankprofile + "shiftPow_succ", [rankprofile + "antideriv_hasDeriv"])
check(rankprofile + "shiftPow_smooth", [
    rankprofile + "shiftPow_zero", rankprofile + "shiftPow_succ",
    rankprofile + "antideriv_smooth"])
check(rankprofile + "nestedInt_smooth", [rankprofile + "shiftPow_smooth"])
check(rankprofile + "prime_weight_bound", [
    rankprofile + "coordLog_le", rankprofile + "coordLog_nonneg",
    rankprofile + "prime_regular", rankprofile + "prime_w_eq"])
check(rankprofile + "nested_prime_limit", [
    rankprofile + "prime_power_uniform", rankprofile + "prime_weight_bound",
    rankprofile + "nestedInt_smooth", rankprofile + "coordLog_le",
    rankprofile + "coordLog_nonneg"])
check(rankprofile + "nestedPrime_abs_le", [
    rankprofile + "coordLog_place_nonneg", rankprofile + "place_sub_pos"])
check(rankprofile + "nestedPrime_defect_le", [
    rankprofile + "nestedPrime_abs_le", rankprofile + "place_sub_pos"])
check(rankprofile + "nested_prime_tendsto", [rankprofile + "nested_prime_limit"])
check(rankprofile + "multiTerm_sum", [
    rankprofile + "multinomial_restrict", rankprofile + "prod_restrict"])
check(rankprofile + "surjSum_multinomial", [
    rankprofile + "subset_sum_unique", rankprofile + "subset_pow",
    rankprofile + "multiTerm_sum"])
check(rankprofile + "sum_injective_image", [rankprofile + "card_injective_fiber"])
check(rankprofile + "extend_apply", [])
check(rankprofile + "multiTerm_reindex", [
    rankprofile + "extend_apply", rankprofile + "extend_zero",
    rankprofile + "multinomial_reindex"])
check(rankprofile + "sum_tuple_succ", [])
check(rankprofile + "nestedPrime_tuple", [rankprofile + "sum_tuple_succ"])
check(rankprofile + "tuple_prod_sum", [])
check(rankprofile + "pinned_prod_sum", [
    rankprofile + "sum_tuple_remove", rankprofile + "tuple_prod_sum"])
check(rankprofile + "pair_prod_bound", [rankprofile + "pinned_prod_sum"])
check(rankprofile + "non_injective_bound", [rankprofile + "pair_prod_bound"])
check(rankprofile + "shiftPow_vanishPast", [])
check(rankprofile + "shiftPow_succ_avg", [
    rankprofile + "shiftPow_zero", rankprofile + "antideriv_hasDeriv",
    rankprofile + "shiftPow_vanishPast"])
check(rankprofile + "shiftPow_eq_iterAvg", [
    rankprofile + "shiftPow_succ_avg", rankprofile + "iterAvg_shift",
    rankprofile + "shiftPow_smooth"])
check(rankprofile + "nestedInt_factorial", [
    rankprofile + "shiftPow_eq_iterAvg", rankprofile + "iterAvg_congr",
    rankprofile + "iterAvg_smul", rankprofile + "iterAvg_add",
    rankprofile + "nestedInt_vanishPast"])
check(rankprofile + "compSum_eq_zero", [])
check(rankprofile + "comp_peel_at", [])
check(rankprofile + "comp_mul", [rankprofile + "comp_peel_at"])
check(rankprofile + "cancelSeq_mul", [
    rankprofile + "comp_mul", rankprofile + "cancelSeq_range",
    rankprofile + "compSum_zero_right"])
check(rankprofile + "cancelSeq_eq", [
    rankprofile + "cancelSeq_mul", rankprofile + "cancelSeq_zero",
    rankprofile + "cancelSeq_one", rankprofile + "cancel_partial"])
check(rankprofile + "nestedPrime_sub", [])
check(rankprofile + "nestedPrime_abs_le_nonneg", [rankprofile + "coordLog_place_nonneg"])
check(rankprofile + "jay_vanishPast", [])
check(rankprofile + "inner_global", [
    rankprofile + "inner_uniform", rankprofile + "common_regular",
    rankprofile + "eval_vanish_of_on", rankprofile + "jay_vanishPast"])
check(rankprofile + "nested_prime_inner", [
    rankprofile + "inner_global", rankprofile + "nested_prime_limit",
    rankprofile + "nestedPrime_sub", rankprofile + "nestedPrime_abs_le_nonneg",
    rankprofile + "prime_weight_bound"])
check(rankprofile + "multiTerm_eq_zero_of_card_lt", [])
check(rankprofile + "multinomial_factorial_sum", [])
check(rankprofile + "tuple_term_sum", [rankprofile + "nestedPrime_tuple"])
check(rankprofile + "group_to_nested", [
    rankprofile + "multiTerm_reindex", rankprofile + "sum_injective_image",
    rankprofile + "tuple_term_sum"])
check(rankprofile + "non_injective_tendsto", [
    rankprofile + "non_injective_bound", rankprofile + "share_pow_tendsto",
    rankprofile + "prime_weight_bound"])
check(rankprofile + "non_injective_group_tendsto", [
    rankprofile + "non_injective_tendsto"])
check(rankprofile + "jay_bound", [rankprofile + "jay_vanishPast"])
check(rankprofile + "inner_bounded", [
    rankprofile + "jay_bound", rankprofile + "inner_global"])
check(rankprofile + "main_group_tendsto", [
    rankprofile + "group_to_nested", rankprofile + "nested_prime_inner",
    rankprofile + "non_injective_group_tendsto", rankprofile + "nestedInt_factorial",
    rankprofile + "multinomial_factorial_sum", rankprofile + "inner_bounded"])
check(rankprofile + "corr_set_le_half", [rankprofile + "mass_meets_set"])
check(rankprofile + "pinned_defect_bound", [rankprofile + "tuple_prod_sum"])
check(rankprofile + "corr_group_to_tuples", [
    rankprofile + "multiTerm_reindex", rankprofile + "sum_injective_image"])
check(rankprofile + "corr_group_tendsto", [
    rankprofile + "corr_set_le_half", rankprofile + "corr_group_to_tuples",
    rankprofile + "pinned_defect_bound", rankprofile + "share_pow_tendsto",
    rankprofile + "prime_weight_bound", rankprofile + "multiTerm_nonneg"])
check(rankprofile + "moment_limit", [
    rankprofile + "moment_grouped", rankprofile + "surjSum_multinomial",
    rankprofile + "powerset_to_sizes", rankprofile + "main_group_tendsto",
    rankprofile + "corr_group_tendsto", rankprofile + "cancelSeq_range"])
check(rankprofile + "source_value", [
    rankprofile + "cancelSeq_eq", rankprofile + "source_one"])
check(rankprofile + "first_coefficients_limit", [
    rankprofile + "moment_limit", rankprofile + "source_value"])
check(rankprofile + "first_coefficients_hold", [
    rankprofile + "first_coefficients_limit"])
leibniz = "Leibniz."
check(leibniz + "iteratedDeriv_sum_prod", [
    leibniz + "hasDerivAt_prod", leibniz + "sum_tuple_succ", leibniz + "multi_cons"])
check(leibniz + "iteratedDeriv_sum_prod₂", [leibniz + "iteratedDeriv_sum_prod"])
check(rankprofile + "mixed_generating_blocks", [
    rankprofile + "pair_tensor", rankprofile + "blockD_zero"])
check(rankprofile + "pair_power_tuples", [
    rankprofile + "mixed_coeff", rankprofile + "mixed_generating_blocks",
    leibniz + "iteratedDeriv_sum_prod₂"])
check(rankprofile + "pair_decompose", [
    rankprofile + "block_split", rankprofile + "block_off",
    rankprofile + "gated_divisor", rankprofile + "split_flip"])
check(rankprofile + "pair_profiles", [
    rankprofile + "profile_flipSet", rankprofile + "cut_flipSet_profile",
    rankprofile + "cut_idem"])
check(rankprofile + "mixed_exact", [
    rankprofile + "pair_power_tuples", rankprofile + "pair_decompose",
    rankprofile + "pair_profiles", rankprofile + "inner_div_pair"])
check(rankprofile + "corr_pair_le", [
    rankprofile + "mass_meets_set", rankprofile + "totalMass_inv"])
check(rankprofile + "blockVal_pure", [
    rankprofile + "blockVal_left_pure", rankprofile + "blockVal_right_pure"])
check(rankprofile + "blockVal_cross", [
    rankprofile + "blockVal_left_mixed", rankprofile + "blockVal_right_mixed",
    rankprofile + "blockVal_none"])
check(rankprofile + "blockVal_tt_bound", [
    rankprofile + "blockVal_both_mixed", rankprofile + "blockVal_both_left",
    rankprofile + "blockVal_both_right"])
check(rankprofile + "blockVal_bound", [
    rankprofile + "blockVal_tt_bound", rankprofile + "blockVal_left_pure",
    rankprofile + "blockVal_none"])
check(rankprofile + "block_prod_bound", [rankprofile + "blockVal_bound"])
check(rankprofile + "block_prod_gate", [rankprofile + "block_gate"])
check(rankprofile + "block_prod_overlap", [
    rankprofile + "block_prod_bound", rankprofile + "blockVal_tt_bound"])
check(rankprofile + "block_prod_cross", [rankprofile + "blockVal_cross"])
check(rankprofile + "block_prod_main", [rankprofile + "blockVal_pure"])
check(rankprofile + "pair_inner_split", [rankprofile + "block_prod_gate"])
check(rankprofile + "pair_main_cross_zero", [rankprofile + "block_prod_cross"])
check(rankprofile + "pair_main_value", [rankprofile + "block_prod_main"])
check(rankprofile + "pure_prod_split", [rankprofile + "supports_disjoint"])
check(rankprofile + "pair_main_factored", [
    rankprofile + "pure_prod_split", rankprofile + "split_subsets_disjoint",
    rankprofile + "sdiff_union_split"])
check(rankprofile + "split_tuple_subsets", [rankprofile + "exists_of_mem_support"])
check(rankprofile + "sum_tuple_subsets_swap", [rankprofile + "split_tuple_subsets"])
check(rankprofile + "multi_restrict", [])
check(rankprofile + "support_restrict", [rankprofile + "multi_restrict"])
check(rankprofile + "multi_split", [])
check(rankprofile + "pure_prod_restrict", [
    rankprofile + "support_restrict", rankprofile + "multi_split"])
check(rankprofile + "pure_prod_coords", [
    rankprofile + "pure_prod_restrict", rankprofile + "support_union_split",
    rankprofile + "images_disjoint", rankprofile + "sep_compl"])
check(rankprofile + "eval_sum", [])
check(rankprofile + "eval_const_mul", [])
check(rankprofile + "sideFun_nested", [])
check(rankprofile + "side_prod_eval", [
    rankprofile + "eval_sum_univ", rankprofile + "eval_const_mul"])
check(rankprofile + "pure_tuple_grouped", [rankprofile + "pure_prod_sign"])
check(rankprofile + "multi_append", [])
check(rankprofile + "support_append", [rankprofile + "multi_append"])
check(rankprofile + "pureProd_append", [rankprofile + "support_append"])
check(rankprofile + "side_eq_tuple", [
    rankprofile + "sum_append", rankprofile + "pureProd_append",
    rankprofile + "shiftOf_append"])
check(rankprofile + "nestedPrime_shift", [])
check(rankprofile + "nestedInt_shift", [])
check(rankprofile + "tuple_nested", [
    rankprofile + "pure_tuple_grouped", rankprofile + "nestedPrime_shift"])
check(rankprofile + "non_inj_abs_le", [])
check(rankprofile + "rest_dominating_tendsto", [])
check(rankprofile + "size_nested_uniform", [])
check(rankprofile + "size_diff_bound", [])
check(rankprofile + "size_rest_uniform", [
    rankprofile + "non_inj_abs_le", rankprofile + "rest_dominating_tendsto"])
check(rankprofile + "tuple_uniform", [
    rankprofile + "tuple_nested", rankprofile + "size_nested_uniform",
    rankprofile + "size_rest_uniform", rankprofile + "size_diff_bound"])
check(rankprofile + "pure_pair_grouped", [rankprofile + "pure_tuple_grouped"])
check(rankprofile + "side_eq_tuple_tuple", [rankprofile + "sideFun_nested"])
check(rankprofile + "side_eq_tuple_base", [rankprofile + "sideFun_nested"])
check(rankprofile + "tupleFun_sub", [])
check(rankprofile + "tuple_weight_le", [rankprofile + "tuple_term_sum"])
check(rankprofile + "tuple_size_abs_le", [rankprofile + "tuple_weight_le", rankprofile + "non_inj_abs_le"])
check(rankprofile + "tuple_abs_le", [rankprofile + "tuple_size_abs_le", rankprofile + "tuple_nested"])
check(rankprofile + "shiftOf_nonneg", [])
check(rankprofile + "tupleFun_vanish", [rankprofile + "shiftOf_nonneg"])
check(rankprofile + "nestedInt_vanish", [])
check(rankprofile + "tupleInt_smooth", [])
check(rankprofile + "tupleInt_vanish", [rankprofile + "nestedInt_vanish"])
check(rankprofile + "tupleInt_test", [rankprofile + "tupleInt_smooth", rankprofile + "tupleInt_vanish"])
check(rankprofile + "side_uniform", [rankprofile + "tuple_abs_le", rankprofile + "tuple_uniform", rankprofile + "side_eq_tuple_base"])
check(rankprofile + "side_bounded", [rankprofile + "side_uniform", rankprofile + "tupleInt_smooth"])
check(rankprofile + "side_prod_uniform", [rankprofile + "side_bounded", rankprofile + "side_uniform"])
check(rankprofile + "side_eval_limit", [rankprofile + "side_prod_uniform"])
check(rankprofile + "pureProd_coords", [rankprofile + "pure_prod_coords"])
check(rankprofile + "shiftOf_restrict", [rankprofile + "support_restrict"])
check(rankprofile + "support_sdiff_image", [rankprofile + "support_union_split", rankprofile + "images_disjoint"])
check(rankprofile + "config_split", [rankprofile + "pureProd_coords", rankprofile + "split_tuple_subsets", rankprofile + "support_sdiff_image"])
check(rankprofile + "sum_filter_comm", [])
check(rankprofile + "tuple_gate_split", [])
check(rankprofile + "config_sum_split", [rankprofile + "config_split", rankprofile + "tuple_gate_split", rankprofile + "sum_filter_comm"])
check(rankprofile + "pureProd_abs", [rankprofile + "pure_prod_sign"])
check(rankprofile + "pure_abs_grouped", [rankprofile + "pureProd_abs"])
check(rankprofile + "pure_abs_sum_le", [rankprofile + "pure_abs_grouped"])
check(rankprofile + "tuple_fiber_split", [])
check(rankprofile + "pureProd_fiber", [rankprofile + "pureProd_abs"])
check(rankprofile + "place_weight_le", [rankprofile + "pureProd_fiber",
                                       rankprofile + "tuple_fiber_split",
                                       rankprofile + "pure_abs_sum_le"])
check(rankprofile + "share_pair_le", [rankprofile + "place_weight_le"])
check(rankprofile + "share_pair_tendsto", [rankprofile + "share_pair_le"])
check(rankprofile + "sum_pair_factor", [])
check(rankprofile + "sum_pair_factor'", [])
check(rankprofile + "gate_iff_disjoint", [rankprofile + "exists_of_mem_support"])
check(rankprofile + "gate_four_le", [rankprofile + "gate_iff_disjoint",
                                    rankprofile + "sum_pair_factor",
                                    rankprofile + "sum_pair_factor'"])
check(rankprofile + "gate_pair_to_four", [])
check(rankprofile + "side_pair_to_four", [])
check(rankprofile + "eval_abs_le", [])
check(rankprofile + "pair_abs_total_le", [rankprofile + "pure_abs_sum_le'"])
check(rankprofile + "shift_eval_bound", [rankprofile + "eval_abs_le"])
check(rankprofile + "gate_block_limit", [rankprofile + "gate_four_le",
                                        rankprofile + "gate_pair_to_four",
                                        rankprofile + "side_pair_to_four",
                                        rankprofile + "share_pair_tendsto",
                                        rankprofile + "pair_abs_total_le",
                                        rankprofile + "shift_eval_bound",
                                        rankprofile + "side_eval_limit"])
check(rankprofile + "sum_card_choose", [])
check(rankprofile + "card_sdiff_univ", [])
check(rankprofile + "config_limit", [rankprofile + "gate_block_limit",
                                    rankprofile + "sum_card_choose",
                                    rankprofile + "card_sdiff_univ"])
check(rankprofile + "nonpure_config_le", [])
check(rankprofile + "nonpure_config_tendsto", [rankprofile + "nonpure_config_le",
                                              rankprofile + "share_pair_tendsto",
                                              rankprofile + "shift_eval_bound"])
check(rankprofile + "place_sum_weight_le", [rankprofile + "place_weight_le"])
check(rankprofile + "place_sum_weight_tendsto", [rankprofile + "place_sum_weight_le"])
check(rankprofile + "pureProd_abs_multi", [rankprofile + "pureProd_abs"])
check(rankprofile + "multi_support_sum", [])
check(rankprofile + "block_weight_le", [rankprofile + "pureProd_abs_multi",
                                       rankprofile + "multi_support_sum"])
check(rankprofile + "jointSupport_mult", [])
check(rankprofile + "overlap_config_le", [rankprofile + "block_prod_overlap",
                                         rankprofile + "block_weight_le",
                                         rankprofile + "jointSupport_mult"])
check(rankprofile + "corr_config_le", [rankprofile + "corr_pair_le",
                                      rankprofile + "block_prod_bound",
                                      rankprofile + "block_weight_le"])
check(rankprofile + "pair_place_sum_tendsto", [rankprofile + "place_sum_weight_tendsto",
                                              rankprofile + "sum_append"])
check(rankprofile + "overlap_tendsto", [rankprofile + "overlap_config_le",
                                       rankprofile + "pair_place_sum_tendsto",
                                       rankprofile + "shift_eval_bound"])
check(rankprofile + "corr_pairs_tendsto", [rankprofile + "corr_config_le",
                                          rankprofile + "pair_place_sum_tendsto"])
check(rankprofile + "tupleInt_collapse", [])
check(rankprofile + "tupleInt_zero_eq", [rankprofile + "tupleInt_collapse"])
check(rankprofile + "tupleInt_one_eq", [rankprofile + "tupleInt_collapse"])
check(rankprofile + "tupleInt_two_le", [rankprofile + "tupleInt_collapse"])
check(rankprofile + "xx_pow", [])
check(rankprofile + "xxy_pow", [])
check(rankprofile + "xxyy_pow", [])
check(rankprofile + "pair_power_eval", [rankprofile + "xx_pow",
                                       rankprofile + "xxy_pow",
                                       rankprofile + "xxyy_pow"])
check(rankprofile + "J_vanishPast", [])
check(rankprofile + "shiftPow_zero_eq_J", [])
check(rankprofile + "iterAvg_two_eq_J", [rankprofile + "shiftPow_zero_eq_J",
                                        rankprofile + "J_vanishPast"])
check(rankprofile + "shiftPow_zero_congr", [])
check(rankprofile + "tupleInt_pair_value", [rankprofile + "tupleInt_zero_eq",
                                           rankprofile + "tupleInt_one_eq",
                                           rankprofile + "tupleInt_two_le",
                                           rankprofile + "iterAvg_two_eq_J",
                                           rankprofile + "shiftPow_zero_congr"])
check(rankprofile + "rank_pair_pointwise", [rankprofile + "pair_power_eval",
                                           rankprofile + "tupleInt_pair_value",
                                           rankprofile + "tupleInt_two_le"])
check(rankprofile + "integral_double_sum", [])
check(rankprofile + "config_value", [rankprofile + "rank_pair_pointwise",
                                    rankprofile + "integral_double_sum"])
check(rankprofile + "pure_of_disjoint", [])
check(rankprofile + "cross_of_not_disjoint", [])
check(rankprofile + "main_config_value", [rankprofile + "pair_main_value",
                                         rankprofile + "main_pairs_reindex",
                                         rankprofile + "pair_main_factored"])
check(rankprofile + "mixed_regroup", [rankprofile + "pair_inner_split",
                                     rankprofile + "pair_main_cross_zero",
                                     rankprofile + "main_config_value",
                                     rankprofile + "cross_of_not_disjoint"])
check(rankprofile + "mixed_coefficients_limit", [rankprofile + "mixed_exact",
                                                rankprofile + "mixed_regroup",
                                                rankprofile + "config_sum_split",
                                                rankprofile + "config_limit",
                                                rankprofile + "config_value",
                                                rankprofile + "nonpure_config_tendsto",
                                                rankprofile + "overlap_tendsto",
                                                rankprofile + "corr_pairs_tendsto"])
check(rankprofile + "mixed_coefficients_hold", [rankprofile + "mixed_coefficients_limit"])
rankmixed = "Arithmetic.RankMixed."
check(rankmixed + "pair_series", [])
check(rankmixed + "triple_hecke", [])
check(rankmixed + "pair_inj", [])
check(rankmixed + "diagonal_mem", [])
check(rankmixed + "diagonal_indicator", [rankmixed + "diagonal_subsingleton"])
check(rankmixed + "diagonal_series", [rankmixed + "diagonal_indicator",
                                     rankmixed + "pair_inj_all",
                                     rankmixed + "diagonal_mem"])
check(rankmixed + "triple_split", [rankmixed + "triple_hecke"])
check(rankmixed + "diagonal_factor", [])
check(rankmixed + "pair_decomposition", [rankmixed + "pair_series",
                                        rankmixed + "diagonal_series",
                                        rankmixed + "diagonal_factor",
                                        rankmixed + "triple_split"])
check(rankmixed + "coeffV_le", [])
check(rankmixed + "diag_summable", [rankmixed + "coeffV_le"])
check(rankmixed + "pair_split_off", [rankmixed + "pair_decomposition",
                                    rankmixed + "diag_summable"])
check(rankmixed + "alpha_sq", [])
check(rankmixed + "inner_coprime", [rankmixed + "alpha_sq"])
check(rankmixed + "pair_split_coprime", [rankmixed + "pair_split_off",
                                        rankmixed + "inner_coprime"])
check(rankmixed + "tau_divisors", [])
check(rankmixed + "offWeight_le", [])
check(rankmixed + "off_summable", [rankmixed + "offWeight_le",
                                  rankmixed + "coeffV_le",
                                  "Arithmetic.Cost.divisorBound"])
check(rankmixed + "mixed_split", [rankmixed + "pair_split_coprime",
                                 rankmixed + "off_summable"])
weightsmooth = "DiffTrace.WeightSmooth."
rankkernel = "Arithmetic.RankKernel."
check(weightsmooth + "log_deriv", [])
check(weightsmooth + "weighted_smooth", [weightsmooth + "log_smooth"])
check(weightsmooth + "weight_two", [weightsmooth + "weighted_smoothAt"])
check(rankkernel + "smooth", [weightsmooth + "weight_two"])
check(rankkernel + "smooth_cut", [rankkernel + "smooth"])
jetbound = "DiffTrace.JetBound."
check(jetbound + "jet_le", [])
check(jetbound + "jet_le_ball", [jetbound + "jet_le"])
check(jetbound + "jet_geometric", [jetbound + "jet_le"])
check(jetbound + "residue_le", [])
check(jetbound + "B_bound", [jetbound + "jet_geometric", jetbound + "residue_le"])
check(rankkernel + "V_near", ["DiffTrace.JetBound.B_bound"])
check(rankkernel + "V_far", [])
check(rankkernel + "V_power", [rankkernel + "V_near", rankkernel + "V_far"])
check(rankkernel + "major_of_weight", [])
check(rankkernel + "major_integrable", [rankkernel + "V_power",
                                       rankkernel + "V_far",
                                       rankkernel + "major_cont"])
check(rankkernel + "tensor_integrable", [rankkernel + "major_integrable"])
check(rankkernel + "norm_eq", [])
check(rankkernel + "measurable", [rankkernel + "smooth"])
check(rankkernel + "integrable", [rankkernel + "measurable",
                                 rankkernel + "tensor_integrable",
                                 rankkernel + "norm_eq"])
check(rankkernel + "modulus_bound", [rankkernel + "norm_eq"])
check(rankkernel + "integral_bound", [rankkernel + "integrable",
                                     rankkernel + "modulus_bound"])
check(rankkernel + "summable_integrals", [rankkernel + "integral_bound"])
rankpoisson = "DoublePoisson.Rank."
check(rankpoisson + "support_kernel", [])
check(rankpoisson + "regular", [rankkernel + "smooth_cut"])
check(rankpoisson + "integral_sum", [rankpoisson + "regular",
                                    rankkernel + "integrable"])
check(rankpoisson + "zero_sum", [rankpoisson + "integral_sum"])
check(rankpoisson + "original_sum", [rankpoisson + "support_kernel"])
check(rankpoisson + "packet_sum", [rankpoisson + "regular"])
check(rankpoisson + "boxes", [rankpoisson + "original_sum",
                             rankpoisson + "zero_sum",
                             rankpoisson + "packet_sum"])
check(rankpoisson + "norm_original_le", [])
check(rankpoisson + "kernel_axis", [])
check(rankpoisson + "weight_two_powers", [rankkernel + "V_far"])
check(rankpoisson + "norm_kernel_le", [])
check(rankpoisson + "original_absolute", [rankpoisson + "norm_original_le",
                                         rankpoisson + "norm_kernel_le",
                                         rankpoisson + "weight_two_powers",
                                         rankpoisson + "kernel_axis"])
check(rankpoisson + "boxes_full", [rankpoisson + "boxes",
                                  rankpoisson + "original_absolute"])
rankoff = "Arithmetic.RankOffSeries."
check(rankoff + "summand", [])
check(rankoff + "root_power", [])
check(rankoff + "root_summable", [rankoff + "root_power"])
check(rankoff + "kernel_quad", [])
check(rankoff + "majorant_summable", [rankoff + "root_summable"])
check(rankoff + "absolute", [rankoff + "kernel_quad",
                            rankoff + "majorant_summable",
                            rankpoisson + "weight_two_powers"])
check(rankoff + "per_indices", [rankoff + "absolute", rankoff + "summand"])
check(rankpoisson + "square_integral", [])
check(rankpoisson + "square_integral_of", [rankpoisson + "square_integral"])
check(rankpoisson + "square_boxes", [rankpoisson + "boxes_full",
                                    rankpoisson + "square_integral_of"])
ranktransform = "Arithmetic.RankTransform."
check(ranktransform + "unweighted", [rankpoisson + "square_boxes",
                                    rankoff + "absolute"])
rankzeta = "Arithmetic.RankDiagonalZeta."
check(rankzeta + "sift_of", ["Arithmetic.DiagonalMellin.sift_mul"])
check(rankzeta + "principal_zeta", [rankzeta + "sift_of"])
check(rankzeta + "incomplete_eq", [rankzeta + "principal_zeta"])
check(rankzeta + "abscissa_le", [])
check(rankzeta + "pole_series", [rankzeta + "incomplete_eq",
                                 rankzeta + "abscissa_le"])
check(rankzeta + "iterated_div", [])
check(rankzeta + "lifted_series", [rankzeta + "pole_series",
                                   rankzeta + "iterated_div",
                                   "DiffTrace.lifted_pole"])
ranksum = "Arithmetic.RankDiagonalSum."
check(ranksum + "iterate_logMul", [])
check(ranksum + "log_term_nonneg", [ranksum + "unitReal_nonneg"])
check(ranksum + "log_summable", [rankzeta + "abscissa_le",
                                 ranksum + "iterate_logMul"])
check(ranksum + "dterm_summable", [ranksum + "log_summable",
                                   rankkernel + "V_far"])
rankline = "Arithmetic.RankDiagonalLine."
check(rankline + "dpacket_eq", [])
check(rankline + "dpacket_sum", [ranksum + "iterate_logMul",
                                 rankzeta + "abscissa_le"])
check(rankline + "dmajor_summable", [ranksum + "log_summable"])
check(rankline + "dpacket_integrable", [rankline + "dpacket_norm"])
check(rankline + "dpacket_integral", [rankline + "dpacket_eq"])
check(rankline + "sum_line", [rankline + "dpacket_sum",
                              rankline + "dmajor_summable",
                              rankline + "dpacket_integrable",
                              rankline + "dpacket_integral"])
rankshift = "DiffTrace."
check(rankshift + "growth_of_bounded", [])
check(rankshift + "shift_of_poly", [rankshift + "growth_of_bounded"])
rankgrowth = "Arithmetic.RankZetaGrowth."
check(rankgrowth + "factor_eq", [])
check(rankgrowth + "euler_bound", [rankgrowth + "factor_eq",
                                   "Arithmetic.DiagonalMellin.prime_bound"])
check(rankgrowth + "incomplete_growth", [rankgrowth + "euler_bound"])
rankdk = "Arithmetic.RankDiagonalKernel."
check(rankdk + "even_shifted", ["DiffTrace.even_eq"])
check(rankdk + "line_eq", [rankdk + "even_shifted",
                           rankzeta + "lifted_series"])
rankstrip = "Arithmetic.RankStripGrowth."
check(rankstrip + "pow_le_aux", [])
check(rankstrip + "growth_add", [rankstrip + "pow_le_aux"])
check(rankstrip + "growth_mul", [rankstrip + "pow_le_aux"])
check(rankstrip + "deriv_growth", [])
check(rankstrip + "lift_growth", [rankstrip + "deriv_growth",
                                  rankstrip + "growth_add",
                                  rankstrip + "growth_mul",
                                  "DiffTrace.lift_analytic"])
check(rankstrip + "stripGrowth_of", [])
rankdg = "Arithmetic.RankDiagonalGrowth."
check(rankdg + "growth_of_punctured", [])
check(rankdg + "growth_scale", [])
check(rankdg + "factor_growth", ["Arithmetic.MellinBounds.factor_norm",
                                 "Arithmetic.MellinBounds.envelope_cont"])
check(rankdg + "exp_growth", [])
check(rankdg + "shift_pow", [])
check(rankdg + "cQ_ne", [])
check(rankdg + "stripped_growth", [rankdg + "cQ_ne", rankdg + "shift_pow",
                                   rankdg + "growth_of_punctured",
                                   "Arithmetic.RankZetaGrowth.incomplete_growth",
                                   "DiffTrace.normalized"])
rankns = "Arithmetic.RankNumeratorStrip."
check(rankns + "dnumerator_diff", ["Arithmetic.MellinBounds.factor_diff",
                                   "DiffTrace.lift_analytic"])
check(rankns + "dnumerator_growth", [rankdg + "stripped_growth",
                                     rankdg + "factor_growth",
                                     rankdg + "exp_growth",
                                     rankstrip + "lift_growth"])
check(rankns + "diagonal_shift", [rankns + "dnumerator_growth",
                                  rankns + "dnumerator_diff",
                                  "Arithmetic.RankDiagonalKernel.line_eq",
                                  rankstrip + "stripGrowth_of"])
rlb = "Arithmetic.RankLiftBound."
check(rlb + "bound_deg", [rankstrip + "pow_le_aux"])
check(rlb + "bound_id_mul", [rankstrip + "pow_le_aux"])
check(rlb + "deriv_bound", [])
check(rlb + "lift_bound", [rlb + "deriv_bound", rlb + "bound_id_mul",
                           rlb + "bound_deg", "DiffTrace.lift_analytic"])
rsc = "Arithmetic.RankScaledTower."
check(rsc + "lift_const_mul", [])
check(rsc + "lift_scale", ["DiffTrace.lift_analytic"])
check(rsc + "tower_eq", [rankdg + "cQ_ne", "DiffTrace.normalized"])
check(rsc + "tower_bound", [rsc + "tower_eq", rankdg + "shift_pow",
                            "Arithmetic.RankZetaGrowth.euler_bound"])
check(rsc + "lift_tower_bound", [rsc + "tower_bound", rlb + "lift_bound"])
rdleft = "Arithmetic.RankDiagonalLeft."
check(rdleft + "factor_divisor", [])
check(rdleft + "numerator_tower", [rdleft + "factor_divisor", rsc + "lift_scale",
                                   rsc + "lift_const_mul"])
check(rdleft + "kernel_cap", [rankdk + "even_shifted", "DiffTrace.modifier_bound"])
check(rdleft + "left_integrand", [rdleft + "kernel_cap", rdleft + "numerator_tower",
                                  "Arithmetic.MellinBounds.product_bound",
                                  "Arithmetic.MellinBounds.polynomial_bound"])
check(rdleft + "left_line", [rdleft + "left_integrand",
                             "Arithmetic.DiagonalMellin.fee_integrable"])
check(rdleft + "diagonal_left", [rdleft + "left_line", rsc + "lift_tower_bound",
                                 "Arithmetic.MellinBounds.negative_envelope"])
rrm = "Arithmetic.RankResidueModel."
check(rrm + "arch_factor", [])
check(rrm + "dnumerator_model", [rrm + "arch_factor"])
check(rrm + "coeff_dnumerator", [rrm + "dnumerator_model", "DiffTrace.rescale"])
check(rrm + "gauss_wave", [])
check(rrm + "residue_model", [rrm + "coeff_dnumerator", rrm + "gauss_wave",
                              "DiffTrace.H_coeff", "DiffTrace.restrict_even",
                              "DiffTrace.coeff_mul"])
rdv = "Arithmetic.RankDiagonalValue."
check(rdv + "cQ_eq_cq", ["Arithmetic.DiagonalMellin.removed_zero"])
check(rdv + "value_cast", [rdv + "cQ_eq_cq", "DiffTrace.D_coeff", "DiffTrace.twist_series"])
check(rdv + "diagonal_value", [rdleft + "diagonal_left", rrm + "residue_model",
                               "Arithmetic.RankDiagonalLine.sum_line",
                               "Arithmetic.RankNumeratorStrip.diagonal_shift"])
rdi = "Arithmetic.RankDiagonalInner."
check(rdi + "wcoeff_cast", ["DiffTrace.twist_series", "DiffTrace.arch_real"])
check(rdi + "residue_split", [rdi + "wcoeff_cast", "DiffTrace.B_split"])
check(rdi + "inner_split", [rdi + "residue_split", "DiffTrace.B_eq"])
check(rdi + "value_pairing", [rdi + "wcoeff_cast", rdv + "value_cast", "DiffTrace.double_eq",
                              rdv + "cQ_eq_cq"])
check(rdi + "inner_value", [rdi + "inner_split", rdi + "value_pairing",
                            rdv + "diagonal_value"])
rez = "Arithmetic.RankEulerZero."
check(rez + "iter_diff", ["DiffTrace.iter_vertical", "DiffTrace.vertical_diff"])
check(rez + "complement", ["DiffTrace.move_line"])
check(rez + "jet_diff", [rez + "iter_diff", rez + "complement"])
check(rez + "LR", ["DiffTrace.V_high", "DiffTrace.V_low"])
check(rez + "jet_bound", [rez + "LR"])
check(rez + "edge", [rez + "jet_bound", rez + "major_zero", rez + "major_top"])
check(rez + "derivative", [rez + "jet_diff", rez + "ladder_zero"])
check(rez + "bounds", [rez + "jet_bound", "Arithmetic.EulerZero.l1_generic", rez + "derivative"])
check(rez + "coprime_error", [rez + "bounds", rez + "vanishes",
                              "Arithmetic.EulerZero.residue_sum",
                              "Arithmetic.EulerZero.vanish_integrable"])
rdw = "Arithmetic.RankDiagonalWeight."
check(rdw + "inner_sub", [])
check(rdw + "inner_weight", [rdi + "inner_value", rez + "coprime_error", rdw + "inner_sub",
                             rez + "summable"])
rwd = "Arithmetic.RankWeightData."
check(rwd + "mono", [])
check(rwd + "data", ["Arithmetic.RankFirst.afe", "Arithmetic.Petersson.estimates",
                     "DiffTrace.V_high", "DiffTrace.V_low"])
check(rwd + "data_pair", [rwd + "data", rwd + "mono"])
rdp = "Arithmetic.RankDiagonalPairs."
check(rdp + "inner_eq", [])
check(rdp + "diagonal_pairs", [rdw + "inner_weight", rdp + "regroup",
                               "Arithmetic.FirstMoment.character"])
rms = "Arithmetic.RankMixedSplit."
check(rms + "mixed_split", [rdp + "diagonal_pairs", rdp + "inner_eq",
                            "Arithmetic.RankMixed.pair_split_coprime",
                            "Arithmetic.RankMixed.off_summable"])
rc = "Arithmetic.RankComplement."
check(rc + "vertical_weight", [])
check(rc + "real_part", ["DiffTrace.line_aux"])
check(rc + "shift", ["DiffTrace.shifted", rc + "vertical_weight"])
check(rc + "transformed", [rc + "shift", rc + "reflect_line", rc + "at_scale",
                           rc + "inner_transform", rc + "product_integrable"])
check(rc + "bessel_complement", [rc + "complex_complement", rc + "real_weight",
                                 rc + "real_part", rc + "shift_B"])
check(rc + "absolute", [rc + "product_integrable", rc + "at_scale"])
rzf = "Arithmetic.RankZeroFrequency."
check(rzf + "zero_integral", [rc + "bessel_complement"])
check(rzf + "contribution", [rzf + "zero_integral", "Poisson.square_zero"])
check(rzf + "zero_frequency", [rzf + "contribution"])
rtd = "Arithmetic.RankTraceDivisors."
check(rtd + "zero_term", [rzf + "contribution"])
check(rtd + "one_divisor", [rtd + "zero_term", "Arithmetic.RankTransform.unweighted"])
check(rtd + "all_divisors", [rtd + "one_divisor"])
rss = "Arithmetic.RankSecondStart."
check(rss + "finite", [rss + "insert"])
check(rss + "split_trace", [rss + "pairing"])
check(rss + "window", [rss + "finite"])
rol = "Arithmetic.RankOffLimit."
check(rol + "limit", [rol + "box_limit", rol + "reordered"])
check(rol + "exact_split", [rol + "limit", rol + "diagonal_limit", rss + "window", rss + "split_trace"])
check(rol + "trace_split", [rol + "exact_split", rtd + "all_divisors"])
ru = "Arithmetic.RankUniform."
check(ru + "arch_norm", ["DiffTrace.arch_eq"])
check(ru + "jet_arch", [ru + "arch_norm", "DiffTrace.JetBound.jet_le"])
check(ru + "B_uniform", [ru + "jet_arch", "DiffTrace.B_eq"])
check(ru + "V_near_uniform", [ru + "B_uniform", "DiffTrace.V_low"])
check(ru + "V_mid_uniform", [ru + "B_uniform", "DiffTrace.V_low"])
check(ru + "decay_uniform", [ru + "V_near_uniform", ru + "V_mid_uniform", "DiffTrace.V_high"])
re_ = "Arithmetic.RankEnvelope."
check(re_ + "entry", [re_ + "envelope", "Arithmetic.DyadicTail.discard_gain",
  "Arithmetic.DyadicTail.radial_modulus"])
rmi = "Arithmetic.RankMild."
check(rmi + "mild_sum", ["Arithmetic.DyadicTail.profile_sum"])
check(rmi + "mild_integral", [rmi + "near_integral", rmi + "far_integral"])
check(rmi + "mildProduct_integral", [rmi + "mild_integral"])
rdt = "Arithmetic.RankDyadicTail."
check(rdt + "section_bound", ["Arithmetic.RankEnvelope.entry",
  "Arithmetic.DyadicTail.budget_pos"])
check(rdt + "lattice", [rdt + "discarded", "Arithmetic.DyadicTail.array",
  "Arithmetic.RankMild.mildProduct_nat_le"])
check(rdt + "quadrant", [rdt + "section_bound",
  "Arithmetic.RankMild.mildProduct_integral", "Arithmetic.RankKernel.integrable"])
check(rdt + "setup", ["Arithmetic.RankUniform.decay_uniform",
  "Arithmetic.DyadicTail.exponential"])
check(rdt + "uniform", [rdt + "setup", rdt + "lattice", rdt + "quadrant",
  rdt + "budget_le"])
rbw = "DoublePoisson.Rank."
check(rbw + "packet_remainder", [rbw + "boxes", rbw + "kept_sum",
  rbw + "orig_remainder"])
check(rbw + "lost_norm", [rbw + "packet_remainder", "DoublePoisson.orig_bound",
  "DoublePoisson.p_bound"])
check(rbw + "omitted", ["Arithmetic.RankDyadicTail.uniform", rbw + "apply_bound",
  rbw + "original_absolute", "DoublePoisson.guarded"])
check(rbw + "truncate", ["Arithmetic.RankDyadicTail.uniform",
  rbw + "apply_bound", rbw + "error_bound", "DoublePoisson.Window.keep"])
check(rbw + "wave_truncate", [rbw + "truncate"])
check(rbw + "wave_total", [rbw + "wave_truncate", "DoublePoisson.Window.summed"])
rlc = "Frequency.Rank."
check(rlc + "log_all", [rlc + "source_point", rlc + "window_continuous",
  rlc + "window_compact", "Frequency.change_two", "Frequency.reorder"])
check(rlc + "log_form", [rlc + "log_all"])
rrj = "DiffTrace.RankResidue."
check(rrj + "E_iter_poly", [rrj + "poly_deriv", rrj + "residue_deriv"])
check(rrj + "B_jets", [rrj + "E_poly_le", rrj + "poly_eq",
  "Arithmetic.RankUniform.jet_arch", rrj + "E_iter_congr"])
rwj = "DiffTrace.RankWeight."
check(rwj + "E_iter_add", [rwj + "E_iter_smooth", rwj + "E_smooth"])
check(rwj + "V_jets", [rwj + "E_iter_add", rwj + "B_smooth",
  rwj + "remainder_smooth", "DiffTrace.RankResidue.B_jets"])
fra = "Frequency.Rank."
check(fra + "amplitudes", [fra + "Amp.product_zero", fra + "Amp.product_diff",
  fra + "Amp.profile_coeff", fra + "Jets.multiplied_support",
  "DiffTrace.RankWeight.V_jets", fra + "window_band"])
check(fra + "box_log", [fra + "log_abs_le", "DoublePoisson.Window.lower_index",
  "DoublePoisson.Window.criterion"])
check(fra + "represented", [fra + "box_log"])
check(fra + "summed", [fra + "represented", fra + "frequency_tail",
  fra + "amplitudes", fra + "log_form", fra + "restrict_sum"])
check(fra + "radial_amplitudes", ["DiffTrace.RankWeight.V_jets",
  fra + "Amp.profile_coeff", fra + "window_continuous"])
check(fra + "decay", [fra + "radial_decay", fra + "l1", "Frequency.angle_decay",
  "Frequency.Transition.combine"])
check(fra + "exterior_packet", [fra + "decay", fra + "log_form",
  "Frequency.Transition.criterion"])
check(fra + "exterior_tail", [fra + "exterior_packet", fra + "finite_to_interior",
  fra + "box_log"])
check(fra + "truncate", [fra + "exterior_tail", fra + "window_to_finite",
  "DoublePoisson.Rank.truncate"])
check(fra + "window_jets", [fra + "Amp.axis_bound", fra + "Amp.axis_supp",
  fra + "Amp.separated_zero", "DiffTrace.RankWeight.V_jets"])
check("Arithmetic.Angular.Rank.transform_angular",
  ["Arithmetic.Angular.Rank.pointwise", "Arithmetic.RankKernel.smooth_cut",
   "Arithmetic.Angular.radial"])
check("CandidateSum.Rank.regroup",
  ["CandidateSum.Rank.row", "CandidateSum.Rank.column"])
sgr = "SaddleGeometry.Rank."
check(sgr + "as_quadratic", [sgr + "as_angular", sgr + "normalization",
  "Arithmetic.Angular.Rank.transform_angular", "SaddleGeometry.phase_eq"])
check(sgr + "local_of_estimates", [sgr + "normalization", "SaddleGeometry.off_support",
  "CandidateBoxes.inactive"])
check(sgr + "profile_jets", [sgr + "Profile.formula", sgr + "Profile.controlled",
  sgr + "Profile.first_w", sgr + "Profile.first_h", "DiffTrace.RankWeight.V_jets"])
check(fra + "near_decay", [fra + "near_radial", fra + "l1",
  "Frequency.Near.derivative", "Frequency.Transition.combine"])
check(fra + "large_decay", [fra + "plane_estimate", fra + "l1",
  "Frequency.mid_decay", "Frequency.plane_gap"])
check(fra + "plane_estimate", [fra + "window_jets", "Frequency.Plane.iterate"])
check(sgr + "small_delta", [fra + "near_decay", sgr + "normalization",
  sgr + "box_range"])
check(sgr + "large_delta", [fra + "large_decay", sgr + "normalization",
  sgr + "box_range"])

swr = "StationWeight.Rank."
check(swr + "one_weight", ["DiffTrace.V_high"])
check(swr + "bounded", ["DiffTrace.RankWeight.V_jets"])
check(swr + "point_log", [swr + "star_core", swr + "star_range"])
check(swr + "uniform", [swr + "one_weight", swr + "bounded", swr + "point_log"])
check(swr + "pieces_bound", [swr + "partition", "StationWeight.mass_eq",
  "StationWeight.split"])
check(swr + "main_truncation", [swr + "summed", "StationWeight.mass_bound"])

ctr = "Arithmetic.CandidateTrace.Rank."
spr = "Arithmetic.StationaryPhase.Rank."
check("SaddleSum.Rank.summed_remainder", ["SaddleSum.uniform_difference",
  "SaddleSum.assembled"])
check("CandidateBoxes.Rank.build", ["CandidateBoxes.assemble", "CandidateSum.count"])
check(ctr + "truncate", ["Frequency.Rank.truncate", "CandidateSum.Rank.regroup"])
check(ctr + "inactive", [sgr + "small_delta", sgr + "large_delta"])
check(ctr + "expansion", [ctr + "truncate", ctr + "inactive",
  "CandidateBoxes.Rank.build", swr + "pieces_bound", sgr + "normalization"])
check("Active.Rank.local_data", [sgr + "profile_jets", sgr + "as_quadratic",
  "Active.assemble", "Active.omit", "Active.fresnel"])
check(spr + "expansion", [ctr + "expansion", "Active.Rank.local_data"])
check(spr + "lemma_rank", [spr + "expansion", "SaddleSum.Rank.summed_remainder"])

rrd = "Arithmetic.RankReduction."
check("SaddleSum.Rank.entry_bound", ["SaddleSum.Rank.summed_remainder",
  "SaddleSum.exterior"])
check(rrd + "expansion_at", [spr + "expansion"])
check(rrd + "remainder_estimate", ["SaddleSum.Rank.entry_bound",
  rrd + "expansion_at", "Arithmetic.Reduction.amp"])

rhy = "Arithmetic.RankHyperbola."
check(rhy + "split_index", ["Arithmetic.RankOffLimit.trace_split", rhy + "as_entry"])
check(rhy + "split_dual", [rhy + "split_index", rhy + "entry_split", "Arithmetic.Hyperbola.reindex"])
check(rrd + "split_uniform", ["Arithmetic.RankWeightData.data_pair",
  "Arithmetic.RankDiagonalWeight.inner_weight", rhy + "split_dual",
  spr + "tilt_large"])
check(rrd + "rank_deduction", ["Aggregate.weighted_bound"])
check(rrd + "construct_of_expansion", [rrd + "split_uniform",
  rrd + "remainder_estimate_of_expansion", "Arithmetic.Reduction.enlarge"])
check(rrd + "equation_rank", [rrd + "rank_deduction", rrd + "construct_of_expansion"])

rdb = "Arithmetic.RankDiagonalBound."
check(rdb + "wcoeff_sum", ["Arithmetic.RankUniform.jet_arch", spr + "tilt_large"])
check(rdb + "diagonal_estimate", ["Arithmetic.RankDiagonalPairs.diagonal_pairs",
  rdb + "wcoeff_sum", rdb + "tail_power"])
check(rrd + "diagonal_bound", [rdb + "diagonal_estimate"])
check(rrd + "equation_rank_of_inputs", [rrd + "equation_rank",
  rrd + "expansion_at", rrd + "diagonal_bound"])

check("Arithmetic.Joint.LogTilt.RankProfile.mixed_all",
  [rrd + "equation_rank_of_inputs", "Arithmetic.RankFirst.value_eq"])

rpf = "Arithmetic.Joint.LogTilt.RankProfile."
check(rpf + "rank_theorem", [rpf + "rank_lower_upper", rpf + "mixed_all",
  rpf + "first_coefficients_hold", rpf + "mixed_coefficients_hold"])
check(rpf + "derivative_theorem", [rpf + "derivative_lower", rpf + "mixed_all"])

sm = "SaddleMellin."
check(sm + "gen_uniform", [sm + "gen_weighted", sm + "contract_eq"])
check(sm + "Rank.separation", [sm + "Rank.separated_eq", sm + "Rank.V_eq"])
check(sm + "Rank.common_mass", [sm + "Rank.density_mass", sm + "log_loss"])
check("Scaled.Rank.transfer", [sm + "gen_uniform", sm + "Rank.separation",
  sm + "Rank.common_mass"])
check("Scaled.Rank.main_bound", ["Scaled.Rank.transfer", "Scaled.contract_bound",
  "Scaled.absorb"])
check(rrd + "rank_main", ["Scaled.Rank.main_bound", "Scaled.square_factors"])
check(rrd + "equation_rank_free", [rrd + "rank_main", rrd + "diagonal_bound",
  rrd + "split_uniform", "Arithmetic.DualFinal.sum_bound"])
check(rrd + "equation_rank_of_inputs_free", [rrd + "equation_rank_free",
  rrd + "expansion_at"])
check(rpf + "mixed_all_free", [rrd + "equation_rank_of_inputs_free",
  "Arithmetic.RankFirst.value_eq"])
check(rpf + "rank_theorem_free", [rpf + "rank_lower_upper", rpf + "mixed_all_free"])
check(rpf + "derivative_theorem_free", [rpf + "derivative_lower", rpf + "mixed_all_free"])
check(rpf + "moments_free", [rpf + "harmonic_modes", rpf + "mixed_all_free",
  rpf + "first_all", rpf + "first_coefficients_hold", rpf + "mixed_coefficients_hold"])

# §5: the vertical contour shift, no longer a premise
mb = "Arithmetic.MellinBounds."
check(mb + "contour_pos", [mb + "rect_zero", mb + "horizontal_tendsto",
  mb + "line_integrable_of_bounded"])
check(mb + "contour_neg", [mb + "rect_zero", mb + "polePart_horizontal",
  mb + "vertical_split", mb + "two_arctan_pos", mb + "two_arctan_neg"])
check(mb + "vertical_split", [mb + "dslope_eq", mb + "pole_integral"])
check(mb + "dslope_eq", [mb + "dslope_quot"])
check(mb + "pole_integral", [mb + "pole_deriv"])
check(mb + "polePart_horizontal", [mb + "dslope_side", mb + "horizontal_le"])
check(mb + "polePart_diff", [mb + "dslope_diff"])
check(mb + "horizontal_tendsto", [mb + "gauss_side", mb + "horizontal_le",
  mb + "gauss_over_linear"])
check(mb + "contour_holds", [mb + "contour_pos", mb + "contour_neg"])
check(mb + "inputs_hold", [mb + "contour_holds"])

# §21.1: the shift with a pole of order j+1, no longer a premise
ty = "Taylor."
dtx = "DiffTrace."
check(ty + "peel", [ty + "rem_step"])
check(ty + "coeff_eq_of_expansion", [ty + "peel", ty + "poly_eq_zero"])
check(ty + "coeff_mul'", [ty + "prod_truncate", ty + "coeff_eq_of_expansion"])
check(ty + "coeff_comp_sq", [ty + "sum_even_pow", ty + "coeff_eq_of_expansion"])
check(ty + "coeff_eq_deriv", [ty + "iteratedDeriv_id_mul"])
check(ty + "iteratedDeriv_id_mul", [ty + "diff_iteratedDeriv"])
check(dtx + "coeff_base", [ty + "coeff_mul'", ty + "coeff_poly", ty + "coeff_exp"])
check(dtx + "coeff_num", [dtx + "coeff_base", ty + "coeff_comp_sq",
  ty + "sum_even_weight", ty + "coeff_eq_deriv", ty + "coeff_mul'"])
check(dtx + "zpow_integral", [dtx + "line_zpow_deriv"])
check(dtx + "zpow_tendsto", [dtx + "zpow_integral"])
check(dtx + "truncated_split", [dtx + "integrand_eq", dtx + "integrand_split"])
check(dtx + "rem_horizontal_le", [dtx + "integrand_horizontal"])
check(dtx + "pole_limit", [dtx + "zpow_tendsto"])

# §21.1: the shift for a test function of polynomial growth
pg = "PolyGauss."
check(pg + "poly_le_gauss", [pg + "pow_le_exp"])
check(pg + "integrable_poly_damping", [pg + "poly_le_gauss"])
check(pg + "tendsto_poly_gauss", [pg + "poly_le_gauss"])
check(dtx + "line_integrable_of_poly_bound", [pg + "integrable_poly_damping"])
check(dtx + "F_poly_pt", [dtx + "abs_le_max"])
check(dtx + "rem_horizontal_tendsto", [dtx + "rem_horizontal_le", dtx + "F_poly_pt",
  pg + "tendsto_poly_gauss"])
check(dtx + "integrand_integrable", [dtx + "line_integrable_of_poly_bound",
  dtx + "F_poly_pt"])
check(dtx + "polyshift_holds", [dtx + "truncated_split", dtx + "integrand_integrable",
  dtx + "pole_limit", dtx + "rem_horizontal_tendsto", dtx + "coeff_num"])
check(dtx + "shift_holds", [dtx + "polyshift_holds", dtx + "shift_of_poly"])

# Register claims that no check reached before 22 December 2026.  Their
# premises were therefore absent from the surface computed by
# tools/premises.py, which reads its endpoints from this file.
check("ClassicalFour.lemma_4_1", ["ClassicalFour.bf_rapid",
  "ClassicalFour.finite_error", "Arithmetic.Cost.divisorBound"])
check("Scaled.support", ["Poisson.additive", "SaddleSum.coefficient_eq"])
check("Scaled.covered", ["Scaled.row_exists", "SaddleSum.mem_candidates"])
check("Residue.identify", ["Residue.pairing", "Residue.parity"])
check("Residue.conditional_rank", ["Residue.estimates", "Rank.Twists.density_tail"])
check("General.intersection_limit", ["General.threshold",
  "General.Experiment.mass_le"])
check("Arithmetic.Large.theorem20_4", ["Arithmetic.Large.count",
  "Arithmetic.Large.cubic_uniform", "Arithmetic.Large.weight_uniform"])
check("Arithmetic.Large.theorem20_5", ["Arithmetic.Large.exponential_sequence"])
check("Arithmetic.VariableList.small_products",
  ["Arithmetic.Sieve.SmallProduct.mixed", "Arithmetic.VariableList.finite_union"],
  smoothing=True)
check("Exceptions.ListCharacters.Batch.theorem_20_1",
  ["Arithmetic.Transfer.from_formulas", "Exceptions.ListCharacters.Batch.both"],
  smoothing=True)
check("Exceptions.ListCharacters.Batch.corollary_20_2",
  ["Exceptions.ListCharacters.Batch.theorem_20_1"], smoothing=True)

# Every declaration in docs/Final.tsv must have a direct check.
check("Arithmetic.TraceBounds.equation_2_2", ["Arithmetic.FirstMoment.equation_2_2"])
check("Arithmetic.TraceBounds.equation_2_3", ["Arithmetic.StationaryPhase.equation_2_3"])
check("Arithmetic.TraceBounds.equation_2_4_square", ["Arithmetic.TraceBounds.equation_2_1"])
check("Arithmetic.StationaryPhase.lemma_6_1", ["Arithmetic.StationaryPhase.expansion"])
check("Arithmetic.StationaryPhase.lemma_6_1_from_formulas", ["Arithmetic.StationaryPhase.lemma_6_1", "Arithmetic.MellinBounds.inputs_hold", "Arithmetic.Cost.divisorBound"])
check("Arithmetic.Joint.VaryProjection.simultaneous_and_plus", ["Arithmetic.Transfer.from_formulas"], smoothing=True)
check("Arithmetic.Joint.VaryProjection.Trimmed.moving_joint", ["Arithmetic.Transfer.from_formulas", "Arithmetic.Joint.VaryProjection.Trimmed.theorem_1_2"])
check("Arithmetic.Joint.VaryProjection.Trimmed.polylog_joint", ["Arithmetic.Joint.VaryProjection.Trimmed.moving_joint"])
check("Arithmetic.Joint.VaryProjection.individual_polylog", ["Arithmetic.Joint.VaryProjection.simultaneous_and_plus"], smoothing=True)
check("Arithmetic.VariableList.individual_polylog", ["Arithmetic.VariableList.small_products"], smoothing=True)
check("Arithmetic.Large.half_product", ["Arithmetic.Large.theorem20_4"])
check("Arithmetic.Large.fixed_pair", ["Arithmetic.Large.theorem20_4"])
check("Arithmetic.Joint.LogTilt.RankProfile.rank_from_formulas", ["Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free", "Arithmetic.Transfer.from_formulas", "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free", "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold", "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold"])
check("Arithmetic.Joint.LogTilt.RankProfile.derivative_from_formulas", ["Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free", "Arithmetic.Transfer.from_formulas", "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free", "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold", "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold"])
check("Arithmetic.Joint.LogTilt.RankProfile.simple_from_formulas", ["Arithmetic.Joint.LogTilt.RankProfile.simple_lower", "Arithmetic.Transfer.from_formulas", "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free", "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold", "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold"])
check("Arithmetic.Joint.LogTilt.RankProfile.exponential_from_formulas", ["Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free", "Arithmetic.Transfer.from_formulas", "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free", "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold", "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold", "RankTail.tail_bound", "RankTail.expansion"])
check("Arithmetic.Joint.LogTilt.RankProfile.polyE_formula", [])
check("Arithmetic.Joint.LogTilt.RankProfile.polynomial_moments", ["Arithmetic.Joint.LogTilt.RankProfile.poly_first", "Arithmetic.Joint.LogTilt.RankProfile.poly_mixed", "Arithmetic.Joint.LogTilt.RankProfile.Modes.polynomial", "Arithmetic.Joint.LogTilt.RankProfile.harmonic_modes", "Arithmetic.Joint.LogTilt.RankProfile.first_all", "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free", "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold", "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold", "Residue.identify", "Rank.boundary", "Rank.cov_add"])
check("Arithmetic.Joint.LogTilt.RankProfile.polyY_formula", [])

# Auxiliary conclusions of 1.2, 4.1 and 19.2, including both local laws.
check("Arithmetic.Joint.Intervals.window_laws",
      ["Arithmetic.Joint.Intervals.ordinary_surplus", "Arithmetic.Joint.Intervals.harmonic_surplus"])
check("Arithmetic.Joint.Intervals.windows_from_formulas",
      ["Arithmetic.Joint.Intervals.window_laws", "Arithmetic.Transfer.from_formulas"])
check("ClassicalFour.amplitude_bound", ["ClassicalFour.ratio_step"])
check("Arithmetic.Joint.PrimeSpan.bounded_loss",
      ["Arithmetic.Joint.PrimeSpan.ray_mass", "Arithmetic.Joint.PrimeSpan.short_trace", "Span.Row.mass_codimension"])

# Both moment limits at the right endpoint, with no vanishing hypothesis.
check("Arithmetic.Joint.LogTilt.RankProfile.polynomial_moments_continuous", [
    "Arithmetic.Joint.LogTilt.RankProfile.poly_first_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.poly_mixed_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.Modes.polynomial",
    "Arithmetic.Joint.LogTilt.RankProfile.first_all",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free",
    "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold",
    "Arithmetic.Joint.LogTilt.RankProfile.first_smooth",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_smooth",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_source",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_coeff",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_inner",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_polyM",
    "Arithmetic.Joint.LogTilt.RankProfile.single_strip_bound",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_strip_bound",
    "Arithmetic.Joint.LogTilt.RankProfile.closedProfile_eq",
    "Arithmetic.Joint.LogTilt.RankProfile.cdf_strip",
    "Arithmetic.Joint.LogTilt.RankProfile.strip_transfer",
    "Arithmetic.Joint.LogTilt.RankProfile.tapered_source",
    "Arithmetic.Joint.LogTilt.RankProfile.tapered_coeff",
    "Arithmetic.Joint.LogTilt.RankProfile.first_mode_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_mode_continuous",
    "Residue.identify",
    "Rank.boundary",
    "Rank.cov_add"])
check("Arithmetic.Joint.LogTilt.RankProfile.polynomial_moments_smooth", [
    "Arithmetic.Joint.LogTilt.RankProfile.poly_first_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.poly_mixed_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.Modes.polynomial",
    "Arithmetic.Joint.LogTilt.RankProfile.first_all",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free",
    "Arithmetic.Joint.LogTilt.RankProfile.first_coefficients_hold",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_coefficients_hold",
    "Arithmetic.Joint.LogTilt.RankProfile.first_smooth",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_smooth",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_source",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_coeff",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_inner",
    "Arithmetic.Joint.LogTilt.RankProfile.nearby_polyM",
    "Arithmetic.Joint.LogTilt.RankProfile.single_strip_bound",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_strip_bound",
    "Arithmetic.Joint.LogTilt.RankProfile.closedProfile_eq",
    "Arithmetic.Joint.LogTilt.RankProfile.cdf_strip",
    "Arithmetic.Joint.LogTilt.RankProfile.strip_transfer",
    "Arithmetic.Joint.LogTilt.RankProfile.tapered_source",
    "Arithmetic.Joint.LogTilt.RankProfile.tapered_coeff",
    "Arithmetic.Joint.LogTilt.RankProfile.first_mode_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.mixed_mode_continuous",
    "Arithmetic.Joint.LogTilt.RankProfile.polynomial_moments_continuous",
    "Residue.identify",
    "Rank.boundary",
    "Rank.cov_add"])
