import QuadraticTwists.ProductPointwise
import QuadraticTwists.AllProjections
import QuadraticTwists.ProductMode
open QuadraticTwists.Arithmetic QuadraticTwists.Arithmetic.Joint
#print DetectorLength
#print DetectorLength.pad
#check @lemma_14_1
#check @Intervals.lemma_16_2
#print axioms lemma_14_1
#print axioms Intervals.lemma_16_2
#print MixedTrace.Retained
#check @MixedTrace.from_retained
#print axioms MixedTrace.from_retained
#print axioms ProductTail.truncate
#print axioms ProductTail.mode_data
section
variable (a : ℝ) (ha : 0 < a) (hu : a < 1/3)
#check @lemma_14_1 ⟨a,ha,hu⟩
#check Intervals.lemma_16_2 (dl := ⟨a,ha,hu⟩)
end
#print ProductTail.IntegralBound
#check @ProductTail.pointwise
#print axioms ProductTail.pointwise
