import QuadraticTwists.TailLaw
import QuadraticTwists.SharpSizeLaw
import QuadraticTwists.MovingComparison

open QuadraticTwists.Arithmetic.Joint.LogTilt
#print sizeCut
#check @sharper_size
#check @size_liminf
#print axioms sharper_size
#print axioms size_liminf
#print movingHigh
#print movingLow
#print TestRare
#check @moving_comparison
#print axioms moving_comparison

open QuadraticTwists.Arithmetic
example (J : ℕ → Instance) (P : Finset ℕ) (a ξ b : ℝ) (k : ℕ) (i : Fin (J k).F.d)
    (hz : (J k).X.central i = 0) :
    i ∉ movingHigh J P a ξ k ∧
    (i ∈ movingLow J P a ξ b k ↔ b ≤ |(Sieve.box (J k) P a).value i|) := by
  classical
  simp [movingHigh,movingLow,hz]

#check @short_intervals
#check @upper_tail_from_formulas
#print axioms upper_tail_from_formulas
example (J : ℕ → Instance) (l : ℝ) (k : ℕ) (i : Fin (J k).F.d) :
    i ∈ upperTail J l k ↔ i ∉ below J l k := by
  classical
  simp [upperTail,below,not_or]
