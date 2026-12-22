import QuadraticTwists

/-! Verification record: the §21.1 shift holds for a test function of
polynomial growth across the strip, and the bounded case follows. -/
open QuadraticTwists QuadraticTwists.Arithmetic

#check @PolyGauss.pow_le_exp
#check @PolyGauss.poly_le_gauss
#check @PolyGauss.integrable_poly_damping
#check @PolyGauss.tendsto_poly_gauss
#check @DiffTrace.F_poly_pt
#check @DiffTrace.line_integrable_of_poly_bound
#check @DiffTrace.integrand_integrable
#check @DiffTrace.rem_horizontal_tendsto
#check @DiffTrace.polyshift_holds
#check @DiffTrace.shift_holds
#check @Arithmetic.RankReduction.SplitInputs
#check @Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.moments_free

#print axioms DiffTrace.polyshift_holds
#print axioms DiffTrace.shift_holds
#print axioms PolyGauss.integrable_poly_damping
#print axioms Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#print axioms Arithmetic.Joint.LogTilt.RankProfile.moments_free
