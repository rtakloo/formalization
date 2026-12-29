import HilbertAmplitude

/-! §27. The constant on a scaled axis depends only on the cutoff and
the integration order. This constructs the data used by poisson_saving. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory Finset Phase Set
open scoped ContDiff

def factor (b : ℕ) := 1 + ∑ n ∈ range b, (64:ℝ)*|weight n| * 8^n

theorem factor_ge (b : ℕ) : 1 ≤ factor b :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

def axisCost (b : ℕ) (f : ℝ → ℂ) :=
  max (∫ s, ‖f s‖) (max (((∫ s, ‖deriv f s‖) + ∫ s, ‖f s‖) * 12582912)
    (cost b f * (factor b)^b))

theorem axisCost_nonneg (b : ℕ) (f : ℝ → ℂ) : 0 ≤ axisCost b f :=
  (integral_nonneg fun _ => norm_nonneg _).trans (le_max_left _ _)

def uniformAxis {x h j U W : ℝ} (k : ℝ) (b : ℕ) {f : ℝ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hu : 0 < U) (hw : 0 < W)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ s ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, W*s-t*h ∈ Icc (W/4) (4*W)) :
    LocalAxis (max 1 (scale k h j U W)) (axisCost b f) b := by
  apply shiftedAxis hc hf hu hw hx hy (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
  let L := max 1 (scale k h j U W)
  have hl : 1 ≤ L := le_max_left _ _
  have hd : 1 ≤ factor b * L := one_le_mul_of_one_le_of_one_le (factor_ge b) hl
  refine (amplitude_integral b hd hc hf (fun s hs => smooth_shift k smooth_phase hu hw hx (hy s hs))
    ?_).trans ?_
  swap
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (pow_nonneg (zero_le_one.trans hl) _)
  · intro s hs i hi hib
    cases i with
    | zero => omega
    | succ n =>
      have hfac : 64*|weight n| * 8^n ≤ factor b := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        exact single_le_sum (f := fun m => 64*|weight m| * 8^m) (fun _ _ => by positivity)
          (mem_range.mpr hib)
      refine (uniform_phase k hu hw hx s (hy s hs) n).trans ?_
      rw [show 64*scale k h j U W*|weight n| * 8^n =
        64*|weight n| * 8^n * scale k h j U W by ring]
      exact (mul_le_mul hfac (le_max_right _ _) (by unfold scale; positivity)
        (zero_le_one.trans (factor_ge b))).trans (by simpa using pow_le_pow_right₀ hd hi)

end QuadraticTwists.Hilbert.Oscillation
