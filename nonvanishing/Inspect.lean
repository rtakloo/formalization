import QuadraticTwists
open QuadraticTwists QuadraticTwists.Arithmetic

-- Standard inputs and internally proved estimates
#print FirstMoment.External
#print Functional.Completion
#print Petersson.Inputs
#print MellinBounds.Contour
#check @FirstMoment.equation_2_2
#print axioms FirstMoment.equation_2_2
#check @SmoothMellin.estimates
#check @SecondStart.equation_5_2
#check @Complement.bessel_complement
#check @Lattice.trilinear
#check @Poisson.full_separation
#check @CommonPeriod.period_box
#print Sieve.PrimeEstimates
#check @Sieve.normalizers
#print axioms Sieve.normalizers

-- In particular inspect the remaining manuscript-specific hypotheses
#print TraceError.SquareConstruction
#print TraceError.MixedConstruction
#print Sieve.Remainder
#print Sieve.Smoothing
#print Joint.PairRemainder
#print Joint.ProjectedEstimates
#print Transfer.Inputs
#check @Transfer.from_formulas
#check @Transfer.density
#print axioms Transfer.density
#check @Transfer.pair_density
#print axioms Transfer.pair_density
#check @General.intersection_limit
#check @Gaussian.joint
#check @Span.theorem19_2
#check @Exceptions.theorem20_1
#check @Resonance.theorem20_5
#print Residue.CoefficientLimits
#check @RankTail.exponential_rank
#check @RankTail.simple_zeros
#print axioms RankTail.simple_zeros
#check @Hilbert.Comparison.quarter

#check @Sieve.first_mollified
#print axioms Sieve.first_mollified
#check @Sieve.local_uniform
#check @Sieve.polynomial_limit
#print axioms Sieve.polynomial_limit
#check @Sieve.harmonic_nonzero
#print axioms Sieve.harmonic_nonzero

-- §§5–9. Inspect the external results and the two remaining internal steps.
#print SquareTrace.External
#print DoublePoisson.Formula
#print EulerZero.EulerMaclaurin
#print DiagonalMellin.Inputs
#check @Gauss.data
#check @SquareTrace.uniform
#print axioms SquareTrace.uniform
#check @DoublePoisson.Window.moment
#print axioms DoublePoisson.Window.moment
#check @Exterior.support
#print SaddleSum.FourierData
#print SaddleSum.Boxes
#print SaddleSum.Expansion
#print Localization.Local
#check @Localization.stationary
#print Reduction.Stationary
#print Reduction.Packets
#print Reduction.Separated
#check @Pointwise.equation_2_3
#print axioms Pointwise.equation_2_3
#check @Reduction.equation_2_1
#print axioms Reduction.equation_2_1
#check @MixedTrace.equality
#print MixedTrace.Classification
#check @MixedTrace.order_free
#check @MixedCharacter.prefix_bound
#check @MixedDiagonal.weighted
#print MixedReduction.External
#print MixedReduction.Stationary
#print MixedReduction.Packets
#print MixedReduction.Separated
#check @MixedReduction.equation_2_4
#check @MixedReduction.both_orders
#print axioms MixedReduction.both_orders

-- Finite truncation including the two Fourier variables
#print Frequency.Nonstationary
#check @Frequency.log_form
#check @Frequency.amplitudes
#check @FiniteTrace.square_uniform
#print axioms FiniteTrace.square_uniform
#check @FiniteTrace.mixed_uniform
#print axioms FiniteTrace.mixed_uniform
#check @FiniteTrace.dichotomy
#check @SaddleMellin.square_transfer
#check @MobiusBox.equation_8_1
#check @MobiusBox.dual_bound
#print axioms MobiusBox.dual_bound

-- Section 6. General Fourier identities and the final uniform estimates.
#print Active.Fourier
#print StationaryPhase.Inputs
#print Arithmetic.Cost.DivisorBound
#check @Frequency.Directions.direct
#print axioms Frequency.Directions.direct
#check @Frequency.Radial.direct
#check @Frequency.Transition.exterior_bound
#check @Frequency.Plane.estimate
#check @SaddleGeometry.small_delta
#check @SaddleGeometry.large_delta
#check @Active.partial_transform
#check @Active.local_data
#print SaddleSum.main
#print SaddleSum.leading
#print DoublePoisson.Window.full
#check @StationaryPhase.lemma_6_1
#print axioms StationaryPhase.lemma_6_1
#check @StationaryPhase.equation_2_3
#print axioms StationaryPhase.equation_2_3
#check @StationaryPhase.equation_2_1
#print axioms StationaryPhase.equation_2_1
#check @StationaryPhase.equation_2_4
#print axioms StationaryPhase.equation_2_4

-- Sections 3 and 7–9, proved finite estimates and actual trace bounds.
#print TraceError.InRange
#print TraceError.SquareConclusion
#print TraceError.MixedConclusion
#print SquareTrace.External
#print MixedReduction.External
#print Scaled.Factors
#check @Lattice.lemma_3_1
#check @Scaled.lemma_7_1
#check @Scaled.reindex
#check @Scaled.main_bound
#check @DualFinal.square_main
#check @DualFinal.mixed_main
#check @TraceBounds.equation_2_1
#check @TraceBounds.equation_2_2
#check @TraceBounds.equation_2_3
#check @TraceBounds.equation_2_4
#check @TraceBounds.equation_2_4_square
#print axioms Lattice.lemma_3_1
#print axioms Scaled.lemma_7_1
#print axioms TraceBounds.equation_2_1
#print axioms TraceBounds.equation_2_4
#print axioms TraceBounds.equation_2_4_square

-- Sections 10–12. Distinguish the two thresholds.
#print Transfer.Ramanujan
#print Transfer.EichlerSelberg
#print Transfer.SymmetricSquare
#print Moments.Lower
#check @Sieve.sharp_insertion
#check @Sieve.harmonic_nonvanishing
#check @Sieve.local_second
#check @Sieve.polynomial_moments
#check @Transfer.approximation
#check @Sieve.clipped_moments
#check @Sieve.harmonic_sharp
#check @Sieve.sharp_density_from_formulas
#check @Sieve.sharp_quarter
#check @Sieve.both_nonzero
#check @Sieve.density_of_harmonic_smoothing
#check @Joint.pair_of_cross_estimates
#print axioms Sieve.local_second
#print axioms Sieve.sharp_density_from_formulas
#print axioms Sieve.sharp_quarter
#print axioms Sieve.both_nonzero
#print axioms Sieve.density_of_harmonic_smoothing
#print axioms Joint.pair_of_cross_estimates

-- The two smoothing estimates, Theorem 1.4, Corollary 1.5,
-- the individual moments, and the remaining two-twist hypotheses.
#print Transfer.satoTate
#print Transfer.LocalResult
#print Joint.ProjectedEstimates
#check @Sieve.taper_cost_raw
#print axioms Sieve.taper_cost_raw
#check @Typical.quadrature
#print axioms Typical.quadrature
#check @Typical.inversion
#print axioms Typical.inversion
#check @Typical.compare_profile
#print axioms Typical.compare_profile
#check @Typical.model_moment
#print axioms Typical.model_moment
#check @Typical.estimates
#print axioms Typical.estimates
#check @Sieve.lemma_10_1
#print axioms Sieve.lemma_10_1
#check @Sieve.harmonic_smoothing
#print axioms Sieve.harmonic_smoothing
#check @Sieve.density_from_formulas
#print axioms Sieve.density_from_formulas
#check @Sieve.quarter
#print axioms Sieve.quarter
#check @Transfer.satoTate_semicircle
#print axioms Transfer.satoTate_semicircle
#check @Transfer.satoTate_ortho
#print axioms Transfer.satoTate_ortho
#check @Transfer.lemma_11_1
#print axioms Transfer.lemma_11_1
#check @Sieve.continuous_surplus
#print axioms Sieve.continuous_surplus
#check @Sieve.local_from_formulas
#print axioms Sieve.local_from_formulas
#check @Sieve.continuous_moments
#print axioms Sieve.continuous_moments
#check @Sieve.clipped_miss
#print axioms Sieve.clipped_miss
#check @PairData.joint_size
#print axioms PairData.joint_size
#check @Joint.mem_pairSize
#print axioms Joint.mem_pairSize
#check @Joint.pair_size_of_cross_estimates
#print axioms Joint.pair_size_of_cross_estimates

-- Proposition 12.1 and the remaining detector assumptions for Theorem 1.1.
#print MixedInput.AdditiveDavenport
#print MixedInput.phaseSum
#print Sieve.MixedMeans
#print Joint.Tested
#print Joint.DetectorCorrelations
#print Joint.DetectorPowers
#print Joint.HighOn
#print Joint.BothProbabilities
#check @MixedInput.additive_input
#print axioms MixedInput.additive_input
#check @MixedSeries.sieve_step
#print axioms MixedSeries.sieve_step
#check @MixedSeries.square_main
#print axioms MixedSeries.square_main
#check @Sieve.mixed_fixed_identity
#print axioms Sieve.mixed_fixed_identity
#check @Sieve.mixed_insertion
#print axioms Sieve.mixed_insertion
#check @Sieve.mixed_means
#print axioms Sieve.mixed_means
#check @Sieve.proposition_12_1
#print axioms Sieve.proposition_12_1
#check @Sieve.clipped_mixed_on
#print axioms Sieve.clipped_mixed_on
#check @Joint.pair_size_of_projection
#print axioms Joint.pair_size_of_projection
#check @MixedCharacter.chebyshev_bound
#print axioms MixedCharacter.chebyshev_bound
#check @MixedCharacter.mangoldt_bound
#print axioms MixedCharacter.mangoldt_bound
#check @Joint.detector_mean_uniform
#print axioms Joint.detector_mean_uniform
#check @Joint.detector_second_bound
#print axioms Joint.detector_second_bound
#check @Joint.detector_limits
#print axioms Joint.detector_limits
#check @Joint.project_harmonic
#print axioms Joint.project_harmonic
#check @Joint.pair_from_formulas
#print axioms Joint.pair_from_formulas
