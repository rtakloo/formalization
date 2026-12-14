import QuadraticTwists.CentralWindows
open QuadraticTwists.Arithmetic.Joint
#print LogTilt.CentralNonnegative
#print LogTilt.upperEvent
#check @LogTilt.loghi
#print axioms LogTilt.loghi
#print Intervals.centralWindow
#check @Intervals.harmonic_windows
#print axioms Intervals.harmonic_windows
open QuadraticTwists.Arithmetic
example (R : Pair) (I J : Set ℝ) (i : Fin R.F.d) (h : R.X.central i = 0 ∨ R.Y.central i = 0) :
    i ∉ Intervals.centralWindow R I J := by
  classical
  intro hi
  obtain ⟨hx,_,hy,_⟩ := (Finset.mem_filter.mp hi).2
  exact h.elim hx hy
