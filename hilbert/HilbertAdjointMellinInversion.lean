import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §29, lines 6945–6955. The initial line requires only polynomial
decay, obtained by the Gamma recurrence twice. No contour shift. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
set_option maxHeartbeats 600000

theorem adjoint_gamma_majorant (s : ℂ) (hs : 0 < s.re) :
    ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs,GammaIntegral,Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]

theorem adjoint_gamma_decay (t : ℝ) :
    ‖Gamma (1 + t * I)‖ ≤ 2 * (1 + t^2)⁻¹ := by
  let s : ℂ := 1 + t * I
  have hr : s.re = 1 := by simp [s]
  have hi : s.im = t := by simp [s]
  have h0 : s ≠ 0 := fun h => by simp [h] at hr
  have h1 : s + 1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    simp [hr] at e
  have h := adjoint_gamma_majorant (s+1+1) (by simp [hr]; norm_num)
  have hg : Real.Gamma (1+1+1) = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1; norm_num [Nat.factorial]
  rw [Gamma_add_one _ h1,Gamma_add_one _ h0,norm_mul,norm_mul,add_re,add_re,hr,one_re,hg] at h
  have e : ‖s‖^2 = 1+t^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply,hr,hi]; ring
  have g : ‖s‖ ≤ ‖s+1‖ := by
    have e' : ‖s+1‖^2 = 4+t^2 := by
      rw [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,hr,hi,one_re,one_im]; ring
    nlinarith [norm_nonneg (s+1)]
  change ‖Gamma s‖ ≤ _
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← e,sq,mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_right g (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans h

theorem adjoint_gamma_vertical : VerticalIntegrable Gamma 1 := by
  unfold VerticalIntegrable
  simp only [ofReal_one]
  have hc : Continuous (fun t : ℝ => Gamma (1 + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h : ∀ m : ℕ, (1:ℂ) + t * I ≠ -m := by
      intro m hm
      have e := congrArg Complex.re hm
      simp at e
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact (differentiableAt_Gamma _ h).continuousAt.comp
      (f:=fun x : ℝ => 1 + x * I) (by fun_prop)
  exact (integrable_inv_one_add_sq.const_mul 2).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall adjoint_gamma_decay)

theorem adjoint_mellin_inversion (x : ℝ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, (x:ℂ) ^ (-(1 + t * I)) * Gamma (1 + t * I)) =
        (Real.exp (-x) : ℂ) := by
  let f : ℝ → ℂ := fun y => (Real.exp (-y) : ℂ)
  have he (t : ℝ) : mellin f (1 + t * I) = Gamma (1 + t * I) := by
    rw [Gamma_eq_integral (by simp : 0 < ((1:ℂ)+ t * I).re),GammaIntegral,mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => mul_comm _ _
  have hf : MellinConvergent f (1:ℝ) := by
    unfold MellinConvergent
    simpa only [f,smul_eq_mul,mul_comm] using
      (GammaIntegral_convergent (by simp : 0 < ((1:ℝ):ℂ).re))
  have hv := adjoint_gamma_vertical
  unfold VerticalIntegrable at hv
  simp only [ofReal_one] at hv
  have h : VerticalIntegrable (mellin f) 1 := by
    unfold VerticalIntegrable
    simp only [ofReal_one,he]
    exact hv
  have e := mellin_inversion 1 f hx hf h (by unfold f; fun_prop)
  simpa only [mellinInv,ofReal_one,he,smul_eq_mul,f] using e

theorem adjoint_mellin_integrable (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => (x:ℂ) ^ (-(1 + t * I)) * Gamma (1 + t * I)) := by
  apply Integrable.of_integral_ne_zero
  intro h
  have e := adjoint_mellin_inversion x hx
  rw [h,smul_zero] at e
  exact (ofReal_ne_zero.mpr (Real.exp_pos _).ne') e.symm

end QuadraticTwists.Hilbert.Hecke
