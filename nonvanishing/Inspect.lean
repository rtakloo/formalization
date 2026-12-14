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
