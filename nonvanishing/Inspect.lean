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
