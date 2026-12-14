import QuadraticTwists.Frequency

/-! # Mixed derivatives in logarithmic coordinates -/
noncomputable section
namespace QuadraticTwists.Frequency

structure Jets (W : ℝ × ℝ → ℂ) (D : ℕ → ℕ → ℝ) where
  f : ℕ → ℕ → ℝ × ℝ → ℂ
  zero : f 0 0 = W
  cont : ∀ i j, Continuous (f i j)
  supp : ∀ i j p, f i j p ≠ 0 → band p
  dx : ∀ i j p, HasDerivAt (fun s => f i j (slice p (1,0) s)) (f (i+1) j p) 0
  dy : ∀ i j p, HasDerivAt (fun s => f i j (slice p (0,1) s)) (f i (j+1) p) 0
  bound : ∀ i j p, ‖f i j p‖ ≤ D i j

end QuadraticTwists.Frequency
