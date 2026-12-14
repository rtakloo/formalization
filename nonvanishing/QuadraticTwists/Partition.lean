import QuadraticTwists.Threshold
import Mathlib.MeasureTheory.Integral.Prod

/-! # Smooth partitions on the positive quadrant -/
noncomputable section
namespace QuadraticTwists.DoublePoisson
open scoped ContDiff
structure Partition (ι : Type) where
  W : ι → ℝ × ℝ → ℝ
  smooth : ∀ b, ContDiff ℝ ∞ (W b)
  compact : ∀ b, HasCompactSupport (W b)
  quadrant : ∀ b, tsupport (W b) ⊆ {p | 0 < p.1 ∧ 0 < p.2}
  nonneg : ∀ b p, 0 ≤ W b p
  unity : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → HasSum (fun b => W b p) 1
end QuadraticTwists.DoublePoisson
