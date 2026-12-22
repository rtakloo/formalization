import QuadraticTwists.TraceBounds
import QuadraticTwists.LeadingSums

/-!
Record of 2026-12-21: the separated leading sums of §§6-9 are proved,
not assumed.  Both tested bounds are stated with no `Separated`
premise, through `Scaled.main_bound` with the two producers of
`Scaled.Factors`.  The `Separated` predicates of `Reduction` and
`MixedReduction` survive only in the older wrappers, which nothing
downstream calls.
-/

open QuadraticTwists QuadraticTwists.Arithmetic

#check @TraceBounds.equation_2_1
#check @TraceBounds.equation_2_4
#check @TraceBounds.equation_2_4_square
#check @Scaled.main_bound
#check @DualFinal.square_main
#check @DualFinal.mixed_main
#check @Scaled.square_factors
#check @Scaled.mixed_factors

#print axioms TraceBounds.equation_2_1
#print axioms TraceBounds.equation_2_4
#print axioms TraceBounds.equation_2_4_square
#print axioms Scaled.main_bound
#print axioms DualFinal.square_main
#print axioms DualFinal.mixed_main
#print axioms Scaled.square_factors
#print axioms Scaled.mixed_factors
