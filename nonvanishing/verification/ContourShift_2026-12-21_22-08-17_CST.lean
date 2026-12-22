import QuadraticTwists

/-! Verification record: the vertical contour shift of §5 is a theorem,
and the Mellin bundle it feeds is discharged. -/
open QuadraticTwists QuadraticTwists.Arithmetic

#check @Arithmetic.MellinBounds.contour_pos
#check @Arithmetic.MellinBounds.contour_neg
#check @Arithmetic.MellinBounds.contour_holds
#check @Arithmetic.MellinBounds.inputs_hold
#check @Arithmetic.RankReduction.equation_rank_free
#check @Arithmetic.RankReduction.equation_rank_of_inputs_free
#check @Arithmetic.Joint.LogTilt.RankProfile.mixed_all_free
#check @Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free
#check @Arithmetic.Joint.LogTilt.RankProfile.moments_free

#print axioms Arithmetic.MellinBounds.contour_holds
#print axioms Arithmetic.MellinBounds.inputs_hold
#print axioms Arithmetic.Joint.LogTilt.RankProfile.rank_theorem_free
#print axioms Arithmetic.Joint.LogTilt.RankProfile.derivative_theorem_free
#print axioms Arithmetic.Joint.LogTilt.RankProfile.moments_free
