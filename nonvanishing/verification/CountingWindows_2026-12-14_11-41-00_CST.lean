import QuadraticTwists.CountingWindows
open QuadraticTwists.Arithmetic QuadraticTwists.Arithmetic.Joint.Intervals
open QuadraticTwists.Gaussian
#check @theorem_1_2
#print axioms theorem_1_2
#check @window_laws
#print axioms window_laws
#print Transfer.LocalResult
example (R : Pair) : centralWindow R Set.univ Set.univ = R.simultaneous := by
  classical
  ext i
  simp [centralWindow, Pair.simultaneous]
example : rate Set.univ Set.univ = 1 / 10^16 := by simp [rate,normal_univ]
example (I : Set ℝ) : rate ∅ I = 0 := by simp [rate,normal_empty]
example (R : Pair) (I : Set ℝ) : centralWindow R ∅ I = ∅ := by
  classical
  ext i
  simp [centralWindow]
