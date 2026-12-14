import QuadraticTwists.CentralRays
open QuadraticTwists.Arithmetic.Joint
#print LogTilt.centralLog
#print LogTilt.lowerEvent
#check @LogTilt.loglo
#print axioms LogTilt.loglo
#print Intervals.centralRays
#check @Intervals.harmonic_rays
#print axioms Intervals.harmonic_rays

-- Logarithm of zero in Lean is totalized. Check exclusion in both coordinates.
open QuadraticTwists.Arithmetic
example (R : Pair) (l r : ℝ) (i : Fin R.F.d) (h : R.X.central i = 0 ∨ R.Y.central i = 0) :
    i ∉ Intervals.centralRays R l r := by
  intro hi
  obtain ⟨hx,_,hy,_⟩ := (Finset.mem_filter.mp hi).2
  exact h.elim hx hy
