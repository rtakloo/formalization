import HilbertTTRealOuter

/-! §27, v1 lines 6037–6058. Absolute convergence on the real unit
product for each regular t. The majorant separates the two Haar
variables before either integration is performed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
open scoped ENNReal
set_option maxHeartbeats 1400000

def ttCauchyWeight (x : ℝ) := |x| / (1+x^2)

theorem tt_real_den_lower (t a b : ℝ) :
    min 1 (t^2) * ((1+a^2)*(1+b^2)) + 2*(a*b*(1-t)) ≤
      ‖I-b+(a:ℂ)*(t+I*b)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,ofReal_re,ofReal_im,I_re,I_im]
  have h := mul_le_mul_of_nonneg_right (min_le_left 1 (t^2))
    (show 0 ≤ 1+b^2+a^2*b^2 by positivity)
  have h' := mul_le_mul_of_nonneg_right (min_le_right 1 (t^2)) (sq_nonneg a)
  linarith only [h,h']

theorem tt_real_den_power {t a b : ℝ} (ht : t ≠ 0) (hd : 0 < a*b*(1-t))
    {h : ℕ} (hh : 2 ≤ h) :
    (a*b*(1-t) / ‖I-b+(a:ℂ)*(t+I*b)‖^2)^h ≤
      |1-t| / min 1 (t^2) * (ttCauchyWeight a * ttCauchyWeight b) := by
  have hc : 0 < min 1 (t^2) := by positivity
  have hp : 0 < min 1 (t^2) * ((1+a^2)*(1+b^2)) := by positivity
  have he := tt_real_den_lower t a b
  have hm : a*b*(1-t) ≤ ‖I-b+(a:ℂ)*(t+I*b)‖^2 := by linarith
  have hl : min 1 (t^2) * ((1+a^2)*(1+b^2)) ≤ ‖I-b+(a:ℂ)*(t+I*b)‖^2 := by linarith
  calc
    _ ≤ a*b*(1-t) / ‖I-b+(a:ℂ)*(t+I*b)‖^2 := by
      exact pow_le_of_le_one (div_nonneg hd.le (sq_nonneg _))
        ((div_le_one (hd.trans_le hm)).mpr hm) (by omega)
    _ ≤ a*b*(1-t) / (min 1 (t^2) * ((1+a^2)*(1+b^2))) :=
      div_le_div_of_nonneg_left hd.le hp hl
    _ = _ := by
      rw [← abs_of_pos hd,abs_mul,abs_mul,ttCauchyWeight,ttCauchyWeight]
      simp only [div_eq_mul_inv,mul_inv]
      ring

theorem tt_real_abs_bound {t : ℝ} (ht : t ≠ 0) {h : ℕ} (hh : 2 ≤ h) (a b : ℝ) :
    ‖realProjector (2*h-1) !![a*b,a*t;b,1]‖ ≤
      (‖ttRealMass h‖ * (‖betaIntegral h h‖⁻¹ * (|1-t| / min 1 (t^2)))) *
        (ttCauchyWeight a * ttCauchyWeight b) := by
  have hn := norm_pos_iff.mpr (tt_real_mass_ne hh)
  have he : ‖realProjector (2*h-1) !![a*b,a*t;b,1]‖ =
      ‖ttRealMass h‖ * ‖ttRealKernel h t a b‖ := by
    rw [ttRealKernel,norm_conj,norm_div,mul_div_cancel₀ _ hn.ne']
  rw [he,mul_assoc ‖ttRealMass h‖,mul_assoc ‖betaIntegral h h‖⁻¹]
  apply mul_le_mul_of_nonneg_left _ hn.le
  by_cases hd : 0 < a*b*(1-t)
  · rw [tt_real_kernel_pos hh hd,norm_div,norm_div,norm_pow,norm_neg,norm_real,
      Real.norm_eq_abs,abs_of_pos hd,norm_pow,pow_mul,div_right_comm,
      ← div_pow,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (tt_real_den_power ht hd hh) (by positivity)
  rw [tt_real_kernel_zero h (le_of_not_gt hd),norm_zero]
  unfold ttCauchyWeight
  positivity

theorem tt_cauchy_integrable :
    Integrable (fun a : ℝˣ => ttCauchyWeight a.val) mixedRealUnitsMeasure := by
  change Integrable (ttCauchyWeight ∘ Units.val) mixedRealUnitsMeasure
  rw [← mixed_real_val_embedding.integrable_map_iff (g:=ttCauchyWeight),mixed_real_units_map]
  let f := fun y : ℝ => ENNReal.ofReal (|y|⁻¹)
  have hm : Measurable f := by unfold f; fun_prop
  have ht : ∀ᵐ y : ℝ ∂volume, f y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm ht]
  apply integrable_inv_one_add_sq.congr
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_not_mem volume] with x hx
  rw [show (f x).toReal = |x|⁻¹ from ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,ttCauchyWeight,← mul_div_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hx),one_div]

theorem tt_real_measurable (h : ℕ) (t : ℝ) :
    Measurable (fun p : ℝˣ × ℝˣ => realProjector (2*h-1) (ttRegularMatrix t p)) := by
  have ha : Measurable (fun p : ℝˣ × ℝˣ => p.1.val) :=
    mixed_real_val_embedding.measurable.comp measurable_fst
  have hb : Measurable (fun p : ℝˣ × ℝˣ => p.2.val) :=
    mixed_real_val_embedding.measurable.comp measurable_snd
  simp [realProjector,ttRegularMatrix,Matrix.det_fin_two]
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · fun_prop
  · exact measurable_const

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hρ

theorem tt_real_absolute {t : ℝ} (ht : t ≠ 0) {h : ℕ} (hh : 2 ≤ h) :
    Integrable (fun p : ℝˣ × ℝˣ => realProjector (2*h-1) (ttRegularMatrix t p)) (ρ.prod ρ) := by
  rw [mixed_real_unit_window_unique ρ hρ]
  letI := mixed_real_units_sigma_finite
  exact ((tt_cauchy_integrable.mul_prod tt_cauchy_integrable).const_mul
    (‖ttRealMass h‖ * (‖betaIntegral h h‖⁻¹ * (|1-t| / min 1 (t^2))))).mono'
      (tt_real_measurable h t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => tt_real_abs_bound ht hh p.1 p.2)

theorem tt_real_product_integral {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : t ≠ 1) (ht0 : t ≠ 0) :
    (∫ p : ℝˣ × ℝˣ, realProjector (2*h-1) (ttRegularMatrix t p) ∂ρ.prod ρ) /
      (∫ y : ℝˣ, realProjector (2*h-1) !![y.val,0;0,1] ∂ρ) = ttLinePair h t := by
  letI : SigmaFinite ρ := by
    rw [mixed_real_unit_window_unique ρ hρ]
    exact mixed_real_units_sigma_finite
  rw [integral_prod_symm _ (tt_real_absolute ρ hρ ht0 hh)]
  exact tt_real_iterated ρ hρ hh ht ht0

end QuadraticTwists.Hilbert.Hecke
