import HilbertOscillation

/-! §27. One integration by parts for an active place. The phase
derivative d is extended without zeros. Bounds for its reciprocal and
the derivative of that reciprocal cost 1/L in the scaled variable. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory

theorem quotient_point {a b : ℂ} {d e L C : ℝ} (hd : d ≠ 0)
    (h₁ : 1/|d| ≤ C/L) (h₂ : |e|/|d|^2 ≤ C/L) :
    ‖(b * (d:ℂ) - a * (e:ℂ))/(d:ℂ)^2‖ ≤ (‖b‖+‖a‖)*(C/L) := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,add_div,add_mul]
  apply add_le_add
  · rw [show ‖b‖*|d|/|d|^2 = ‖b‖*(1/|d|) by field_simp; rw [mul_assoc,← sq,sq_abs]]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

theorem active_zero {p d e : ℝ → ℝ} {f g : ℝ → ℂ} {L C : ℝ}
    (hp : ∀ x, HasDerivAt p (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (he : Continuous e)
    (hn : ∀ x, d x ≠ 0) (hi : Integrable f) (hj : Integrable g)
    (h₁ : ∀ x, 1/|d x| ≤ C/L) (h₂ : ∀ x, |e x|/|d x|^2 ≤ C/L) :
    ‖osc p f‖ ≤ ((∫ x, ‖g x‖) + ∫ x, ‖f x‖) * (C/L) := by
  let Q := fun x => f x / (d x : ℂ)
  let D := fun x => (g x * (d x:ℂ) - f x * (e x:ℂ))/(d x:ℂ)^2
  have hz (x) : (d x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn x)
  have hq (x) : HasDerivAt Q (D x) x := (hf x).div (hd x).ofReal_comp (hz x)
  have cq : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cD : Continuous D := by
    unfold D
    exact ((hg.mul (Complex.continuous_ofReal.comp cd)).sub (cf.mul (Complex.continuous_ofReal.comp he))).div ((Complex.continuous_ofReal.comp cd).pow 2)
      (fun x => pow_ne_zero _ (hz x))
  have hQ : Integrable Q := (hi.norm.mul_const (C/L)).mono' cq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change ‖f x/(d x:ℂ)‖ ≤ ‖f x‖*(C/L)
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,← mul_one_div]
      exact mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg _))
  have hbound (x) : ‖D x‖ ≤ (‖g x‖+‖f x‖)*(C/L) :=
    quotient_point (hn x) (h₁ x) (h₂ x)
  have hmaj := (hj.norm.add hi.norm).mul_const (C/L)
  have hD : Integrable D := hmaj.mono' cD.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  rw [parts hp hq hi hQ hD (fun x => mul_div_cancel₀ _ (hz x))]
  refine (trivial_bound p D).trans ?_
  rw [← integral_add hj.norm hi.norm,← integral_mul_const]
  exact integral_mono hD.norm hmaj hbound

end QuadraticTwists.Hilbert.Oscillation
