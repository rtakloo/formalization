import QuadraticTwists.RankSecondStart
import QuadraticTwists.RankOffLimit

open QuadraticTwists.Arithmetic

#check @RankSecondStart.finite
#check @RankSecondStart.split_trace
#check @RankSecondStart.window
#check @RankOffLimit.limit
#check @RankOffLimit.diagonal_limit
#check @RankOffLimit.exact_split
#check @RankOffLimit.trace_split
#print axioms QuadraticTwists.Arithmetic.RankOffLimit.exact_split
#print axioms QuadraticTwists.Arithmetic.RankOffLimit.trace_split
