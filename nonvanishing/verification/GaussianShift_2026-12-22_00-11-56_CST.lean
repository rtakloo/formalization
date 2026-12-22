import QuadraticTwists

/-! Verification record: the §21.1 shift with a pole of order `j+1` is a
theorem, and the §21 statements no longer assume it. -/
open QuadraticTwists QuadraticTwists.Arithmetic

#check @Taylor.peel
#check @Taylor.coeff_eq_of_expansion
#check @Taylor.coeff_mul'
#check @Taylor.coeff_eq_deriv
#check @DiffTrace.coeff_num
#check @DiffTrace.truncated_split
#check @DiffTrace.pole_limit
#check @DiffTrace.rem_horizontal_tendsto
#check @DiffTrace.shift_holds
#check @Arithmetic.RankReduction.rank_main
#check @Arithmetic.RankReduction.equation_rank_free
#check @Arithmetic.RankReduction.equation_rank_of_inputs_free
#check @Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free
#check @Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.moments_free

#print axioms DiffTrace.shift_holds
#print axioms DiffTrace.coeff_num
#print axioms Taylor.coeff_eq_deriv
#print axioms Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#print axioms Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free
#print axioms Arithmetic.Joint.LogTilt.RankProfile.moments_free
