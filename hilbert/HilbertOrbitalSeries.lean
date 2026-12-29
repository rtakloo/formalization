import HilbertOrbits
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! §25. Integrate the exponential series over the second real coordinate.
The dominating function is exp(‖z‖) times the unexpanded amplitude. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Filter

def line (y : ℝ) : ℂ := 1 + (y:ℂ)*I

theorem line_norm (y : ℝ) : 1 ≤ ‖line y‖ := by
  simpa [line] using abs_re_le_norm (line y)

theorem line_ne (y : ℝ) : line y ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (line_norm y))

theorem expand_integral {f : ℝ → ℂ} (hf : Integrable f) (z : ℂ) :
    HasSum (fun n : ℕ => z^n / n.factorial * ∫ y, f y / (line y)^n)
      (∫ y, f y * exp (z / line y)) := by
  let g := fun (n : ℕ) (y : ℝ) => f y * ((z / line y)^n / n.factorial)
  let B := fun (n : ℕ) (y : ℝ) => ‖f y‖ * ‖z^n / (n.factorial:ℂ)‖
  have hs := NormedSpace.norm_expSeries_div_summable ℂ z
  have he (y : ℝ) : HasSum (fun n => g n y) (f y * exp (z / line y)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℂ (z / line y)).mul_left _
  have hm (n : ℕ) : AEStronglyMeasurable (g n) volume := by
    have hl : Continuous line := by unfold line; fun_prop
    exact hf.aestronglyMeasurable.mul
      ((((continuous_const.div hl line_ne).pow n).div_const _).aestronglyMeasurable)
  have hb (n : ℕ) : ∀ᵐ y ∂volume, ‖g n y‖ ≤ B n y := by
    filter_upwards with y
    unfold g B
    rw [norm_mul,div_pow,div_right_comm,norm_div]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact div_le_self (norm_nonneg _) (by rw [norm_pow]; exact one_le_pow₀ (line_norm y))
  have hi : Integrable (fun y => ∑' n, B n y) := by
    simp only [B,tsum_mul_left]
    exact hf.norm.mul_const _
  have h := hasSum_integral_of_dominated_convergence B hm hb
    (Eventually.of_forall fun y => hs.mul_left ‖f y‖) hi (Eventually.of_forall he)
  refine h.congr_fun fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  unfold g
  rw [div_pow]
  ring

end QuadraticTwists.Hilbert.Hecke
