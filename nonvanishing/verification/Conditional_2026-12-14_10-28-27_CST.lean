import QuadraticTwists.CombinedDetector
import QuadraticTwists.ConditionalWindow

open QuadraticTwists QuadraticTwists.Arithmetic.Joint
#check @cubic_normalized
#print axioms cubic_normalized
#check @Gaussian.WindowData.moments
#print Intervals.DetectorRows
#check @Intervals.conditional_window
#print axioms Intervals.conditional_window

-- Degenerate rectangles cannot be normalized by this theorem.
example (m : ℝ) (J : Set ℝ) :
    ¬ 0 < m * (Gaussian.normalMass ∅ * Gaussian.normalMass J) := by
  simp [Gaussian.normal_empty]

-- Full rectangle recovers the original mass.
example (m : ℝ) : m * (Gaussian.normalMass Set.univ * Gaussian.normalMass Set.univ) = m := by
  simp [Gaussian.normal_univ]
