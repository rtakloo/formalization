import QuadraticTwists

/-!
Record of 2026-12-21: the premise audit.  The six predicates that the
audit classifies as arguments of the manuscript standing as hypotheses,
and the theorems that carry them.  No endpoint of the claim register
appears here; see docs/Premises.md and verification/premises-audit.log.
-/

open QuadraticTwists QuadraticTwists.Arithmetic
open QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile

-- the obligations
#check @RankSeparated
#check @RankReduction.Separated
#check @RankReduction.RankConstruction
#check @RankReduction.DiagonalBound
#check @RankReduction.ExpansionAt
#check @ProductTail.IntegralBound

-- the theorems that carry them, none of which the register names
#check @rank_theorem
#check @derivative_theorem
#check @mixed_all
#check @RankReduction.equation_rank
#check @RankReduction.equation_rank_of_inputs
#check @RankReduction.construct_of_expansion
#check @RankReduction.rank_deduction
#check @ProductTail.pointwise

-- the register's §21 endpoints, free of all six
#check @rank_theorem_free
#check @derivative_theorem_free
#check @moments_free
#print axioms rank_theorem_free
#print axioms derivative_theorem_free
#print axioms moments_free
