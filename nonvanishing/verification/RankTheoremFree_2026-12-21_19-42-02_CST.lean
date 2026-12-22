import QuadraticTwists.RankTheoremFree

/-!
Record of 2026-12-21: the lattice counting of §8 for the differentiated
stationary terms is proved, so Theorem 21.1 and its rank-one
application assume no separation premise.
-/

open QuadraticTwists QuadraticTwists.Arithmetic
open QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile

#check @SaddleMellin.gen_uniform
#check @SaddleMellin.Rank.separation
#check @SaddleMellin.Rank.common_mass
#check @Scaled.Rank.tilt_ge
#check @Scaled.Rank.transfer
#check @Scaled.Rank.main_bound
#check @RankReduction.rank_main
#check @RankReduction.equation_rank_free
#check @RankReduction.equation_rank_of_inputs_free
#check @mixed_all_free
#check @rank_theorem_free
#check @derivative_theorem_free

#print axioms SaddleMellin.gen_uniform
#print axioms SaddleMellin.Rank.separation
#print axioms SaddleMellin.Rank.common_mass
#print axioms Scaled.Rank.tilt_ge
#print axioms Scaled.Rank.transfer
#print axioms Scaled.Rank.main_bound
#print axioms RankReduction.rank_main
#print axioms RankReduction.equation_rank_free
#print axioms RankReduction.equation_rank_of_inputs_free
#print axioms mixed_all_free
#print axioms rank_theorem_free
#print axioms derivative_theorem_free
