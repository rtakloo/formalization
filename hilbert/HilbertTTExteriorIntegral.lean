import HilbertTTBetaAmplitude
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §27, v1 lines 6081–6094. The positive integral after the
contour shift. The substitution is on the open half-line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Set MeasureTheory
set_option maxHeartbeats 1500000

theorem tt_cosh_image {c : ℝ} (hc : 0 < c) :
    (fun s => c*(cosh s-1)) '' Ioi (0:ℝ) = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact mul_pos hc (sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt hs)))
  intro hv
  change 0 < v at hv
  let a := 1+v/c
  have ha : 1 < a := lt_add_of_pos_right _ (div_pos hv hc)
  have h : a ≤ cosh (log (2*a)) := by
    rw [cosh_eq,exp_log (by linarith)]
    linarith [exp_pos (-log (2*a))]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc
    (Real.log_pos (by linarith : 1 < 2*a)).le continuous_cosh.continuousOn
    (show a ∈ Icc (cosh 0) (cosh (log (2*a))) from ⟨by rw [cosh_zero]; exact ha.le,h⟩)
  have hn := one_lt_cosh.mp (he.symm ▸ ha : 1 < cosh s)
  refine ⟨s,lt_of_le_of_ne hs.1 hn.symm,?_⟩
  dsimp only
  rw [he,show a = 1+v/c from rfl,add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']

theorem tt_beta_cosh (h : ℕ) {c : ℝ} (hc : 0 < c) :
    ttBeta h c = ↑(∫ s in Ioi (0:ℝ), ((1+c*(cosh s-1))^h)⁻¹) := by
  let f := fun s : ℝ => c*(cosh s-1)
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt f (c*sinh s) (Ioi 0) s :=
    fun s _ => (((Real.hasDerivAt_cosh s).sub_const 1).const_mul c).hasDerivWithinAt
  have hi : InjOn f (Ioi 0) := by
    intro s hs t ht he
    exact cosh_strictMonoOn.injOn (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hs))) (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))
      (sub_left_inj.mp (mul_left_cancel₀ hc.ne' he))
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (ttBetaKernel h c)
  rw [show f '' Ioi 0 = Ioi 0 from tt_cosh_image hc] at e
  rw [ttBeta,e,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  have hp := Real.sinh_pos_iff.mpr hs
  have hv : 0 < f s := mul_pos hc (sub_pos.mpr (one_lt_cosh.mpr hs.ne'))
  have hj : √(f s) * √(f s+2*c) = c*sinh s := by
    rw [← Real.sqrt_mul hv.le,← Real.sqrt_sq (mul_pos hc hp).le]
    congr 1
    unfold f
    linear_combination c^2 * Real.cosh_sq_sub_sinh_sq s
  dsimp only
  rw [abs_of_pos (mul_pos hc hp),Complex.real_smul,ttBetaKernel,
    show (↑(f s):ℂ)+2*c = ↑(f s+2*c) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ f s+2*c),
    Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change _ = ((1+f s)^h)⁻¹
  rw [← hj]
  field_simp
  ring

def ttExterior (h : ℕ) (θ s : ℝ) := ((cosh θ + sinh θ*cosh s)^h)⁻¹

theorem tt_exterior_integral (h : ℕ) {θ : ℝ} (ht : 0 < θ) :
    (↑(∫ s : ℝ, ttExterior h θ s) : ℂ) =
      (↑(2*exp (-(h:ℝ)*θ)) : ℂ) * ttBeta h (↑(sinh θ*exp (-θ)) : ℂ) := by
  let c := sinh θ*exp (-θ)
  have hc : 0 < c := mul_pos (sinh_pos_iff.mpr ht) (exp_pos _)
  have hf (s : ℝ) : ttExterior h θ s =
      exp (-(h:ℝ)*θ) * ((1+c*(cosh s-1))^h)⁻¹ := by
    have he : cosh θ + sinh θ*cosh s = exp θ*(1+c*(cosh s-1)) := by
      have ha : cosh θ + sinh θ = exp θ := by rw [cosh_eq,sinh_eq]; ring
      unfold c
      rw [exp_neg]
      field_simp
      linear_combination ha
    rw [ttExterior,he,mul_pow,mul_inv,neg_mul,exp_neg,Real.exp_nat_mul]
  have he : (∫ s : ℝ, ttExterior h θ s) = 2 * ∫ s in Ioi (0:ℝ), ttExterior h θ s := by
    simpa only [ttExterior,Real.cosh_abs] using (integral_comp_abs (f:=ttExterior h θ))
  rw [he,tt_beta_cosh h hc,← Complex.ofReal_mul]
  simp_rw [hf,integral_const_mul,mul_assoc]

theorem tt_exterior_bound (h : ℕ) (hh : 0 < h) {θ : ℝ} (ht : 0 < θ) :
    |∫ s : ℝ, ttExterior h θ s| ≤
      2 * π / √((h:ℝ)*sinh θ) * exp (-((h:ℝ)-1/2)*θ) := by
  have hp := sinh_pos_iff.mpr ht
  have hc : 0 < sinh θ*exp (-θ) := by positivity
  have hb := tt_beta_amplitude h hh (c:=(↑(sinh θ*exp (-θ)) : ℂ)) hc
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,tt_exterior_integral h ht,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [← mul_assoc (h:ℝ),Real.sqrt_mul (by positivity),show √(exp (-θ)) = exp ((-θ)/2) by rw [← Real.exp_half],
    show -((h:ℝ)-1/2)*θ = -(h:ℝ)*θ - (-θ)/2 by ring,exp_sub]
  ring

theorem tt_exterior_half (h : ℕ) (hh : 0 < h) {θ : ℝ} (ht : 0 < θ) :
    IntegrableOn (ttExterior h θ) (Ioi 0) := by
  have hp := sinh_pos_iff.mpr ht
  have hm : Continuous (ttExterior h θ) := by
    unfold ttExterior
    apply Continuous.inv₀ (by fun_prop)
    intro s
    positivity
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (2 / sinh θ)).mono'
    hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [ttExterior,Real.norm_eq_abs,abs_of_pos (by positivity),Real.exp_neg]
  have ha : 1 ≤ cosh θ + sinh θ * cosh s :=
    (Real.one_le_cosh θ).trans (le_add_of_nonneg_right (by positivity))
  have hb : sinh θ * exp s / 2 ≤ cosh θ + sinh θ*cosh s := by
    rw [Real.cosh_eq s]
    nlinarith [Real.cosh_pos θ,mul_pos hp (exp_pos (-s))]
  have hd := hb.trans (show cosh θ + sinh θ * cosh s ≤ (cosh θ+sinh θ*cosh s)^h by
    simpa using pow_le_pow_right₀ ha (show 1 ≤ h from hh))
  exact (one_div_le_one_div_of_le (by positivity) hd |>.trans_eq (by field_simp)).trans'
    (one_div _).symm.le

theorem tt_exterior_antitone (h : ℕ) (hh : 0 < h) :
    AntitoneOn (fun θ => ∫ s, ttExterior h θ s) (Ioi 0) := by
  have he (θ : ℝ) : (∫ s : ℝ, ttExterior h θ s) = 2 * ∫ s in Ioi (0:ℝ), ttExterior h θ s := by
    simpa only [ttExterior,Real.cosh_abs] using (integral_comp_abs (f:=ttExterior h θ))
  intro θ hθ φ hφ hle
  change 0 < θ at hθ
  change 0 < φ at hφ
  dsimp only
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (tt_exterior_half h hh hφ) (tt_exterior_half h hh hθ)
  intro s
  have hp := Real.sinh_pos_iff.mpr hθ
  have h1 := Real.cosh_strictMonoOn.monotoneOn (mem_Ici.mpr hθ.le) (mem_Ici.mpr hφ.le) hle
  have h2 := Real.sinh_strictMono.monotone hle
  unfold ttExterior
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add h1
      (mul_le_mul_of_nonneg_right h2 (Real.cosh_pos s).le)) h)

theorem tt_exterior_positive (h : ℕ) (hh : 0 < h) {θ : ℝ} (ht : 0 < θ) :
    0 < ∫ s, ttExterior h θ s := by
  have hp := Real.sinh_pos_iff.mpr ht
  have hf (s : ℝ) : 0 < ttExterior h θ s := by unfold ttExterior; positivity
  have he : (∫ s : ℝ, ttExterior h θ s) = 2 * ∫ s in Ioi (0:ℝ), ttExterior h θ s := by
    simpa only [ttExterior,Real.cosh_abs] using (integral_comp_abs (f:=ttExterior h θ))
  rw [he]
  apply mul_pos (by norm_num)
  apply (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall
    (fun s => (hf s).le)) (tt_exterior_half h hh ht)).mpr
  rw [show Function.support (ttExterior h θ) = Set.univ from
    Set.eq_univ_of_forall (fun s => (hf s).ne'),Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  exact isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi)

end QuadraticTwists.Hilbert.Hecke
