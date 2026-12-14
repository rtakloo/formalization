import QuadraticTwists.JointCutoff
open QuadraticTwists QuadraticTwists.Arithmetic.Joint QuadraticTwists.Arithmetic.Joint.Intervals
#check @component_rows
#print axioms component_rows
#print ProjectedEstimates
#check @lemma_16_2_fixed
#print axioms lemma_16_2_fixed
#print Gaussian.cutoffMass
#check @joint_cutoff
#print axioms joint_cutoff

-- Check the tightest three windows against the actual trace margin.
example : Projection.θ * (3/2) * 4 = 1.9998 ∧ Projection.θ * 6 = 1.9998 ∧
    Projection.θ * (1/2) * 12 = 1.9998 := by norm_num [Projection.θ]

-- The numerical component bounds are strict.
example : 3 * (0.91:ℝ)^2 < 1.26^4 ∧ (2.04:ℝ)^3 < 2.29^3 := by norm_num
