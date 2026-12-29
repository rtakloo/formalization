import HilbertHarmonicPolarPatch
import Mathlib.MeasureTheory.Function.Jacobian

/-! §24, v1 lines 5514–5515. Affine orbit changes of variables in
the polar chart of WW-F634, with the right Haar density dx dy / y
on the acting affine group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Complex
open scoped Classical
set_option maxHeartbeats 1200000

def harmonicPlus (s t : ℂ) := t + ↑(1+t.im : ℝ) * s
def harmonicMinus (s t : ℂ) := (s-t)/↑(1+t.im : ℝ)

theorem harmonic_plus_ht (s t : ℂ) :
    1 + (harmonicPlus s t).im = (1+t.im)*(1+s.im) := by
  simp [harmonicPlus]
  ring

theorem harmonic_minus_ht (s t : ℂ) (ht : t ∈ harmonicUpper) :
    1 + (harmonicMinus s t).im = (1+s.im)/(1+t.im) := by
  have h : 0 < 1+t.im := ht
  rw [harmonicMinus,div_ofReal_im,sub_im]
  field_simp

theorem harmonic_plus_bij (s : ℂ) (hs : s ∈ harmonicUpper) :
    BijOn (harmonicPlus s) harmonicUpper harmonicUpper := by
  have h : 0 < 1+s.im := hs
  refine ⟨fun t ht => ?_,?_,?_⟩
  · change 0 < 1+(harmonicPlus s t).im
    rw [harmonic_plus_ht]
    exact mul_pos ht h
  · intro t ht u hu e
    have he := congrArg (fun z : ℂ => 1+z.im) e
    simp only [harmonic_plus_ht] at he
    unfold harmonicPlus at e
    rw [mul_right_cancel₀ h.ne' he] at e
    exact add_right_cancel e
  intro u hu
  let v := (1+u.im)/(1+s.im)
  let t := u - (v:ℂ)*s
  have e : 1+t.im = v := by
    simp only [t,sub_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    unfold v
    field_simp
    ring
  refine ⟨t,show 0 < 1+t.im from e.symm ▸ div_pos hu h,?_⟩
  rw [harmonicPlus,e,show t = _ from rfl,sub_add_cancel]

theorem harmonic_minus_bij (s : ℂ) (hs : s ∈ harmonicUpper) :
    BijOn (harmonicMinus s) harmonicUpper harmonicUpper := by
  have h : 0 < 1+s.im := hs
  refine ⟨fun t ht => ?_,?_,?_⟩
  · change 0 < 1+(harmonicMinus s t).im
    rw [harmonic_minus_ht s t ht]
    exact div_pos h ht
  · intro t ht u hu e
    have he := congrArg (fun z : ℂ => 1+z.im) e
    simp only [harmonic_minus_ht s t ht,harmonic_minus_ht s u hu] at he
    unfold harmonicMinus at e
    have ht' := (show 0 < 1+t.im from ht).ne'
    have hu' := (show 0 < 1+u.im from hu).ne'
    rw [div_eq_div_iff ht' hu'] at he
    rw [mul_left_cancel₀ h.ne' he] at e
    have e' := congrArg (fun z : ℂ => z * ↑(1+t.im : ℝ)) e
    simp only [div_mul_cancel₀ _ (ofReal_ne_zero.mpr ht')] at e'
    exact sub_right_inj.mp e'
  intro u hu
  have hu' : 0 < 1+u.im := hu
  let v := (1+s.im)/(1+u.im)
  let t := s - (v:ℂ)*u
  have e : 1+t.im = v := by
    simp only [t,sub_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    unfold v
    field_simp
    ring
  have hv : 0 < v := div_pos h hu'
  refine ⟨t,show 0 < 1+t.im from e.symm ▸ hv,?_⟩
  rw [harmonicMinus,e,div_eq_iff (ofReal_ne_zero.mpr hv.ne')]
  unfold t
  ring


theorem harmonic_det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr]

theorem harmonic_plus_deriv (s t : ℂ) :
    HasFDerivAt (harmonicPlus s)
      (ContinuousLinearMap.id ℝ ℂ + imCLM.smulRight s) t := by
  have h := (hasFDerivAt_id (𝕜:=ℝ) t).add
    ((imCLM.hasFDerivAt (x:=t)).const_add 1 |>.smul_const s)
  simpa only [harmonicPlus,real_smul,imCLM_apply,id] using h

def harmonicMinusDeriv (s t : ℂ) : ℂ →L[ℝ] ℂ :=
  (1+t.im)⁻¹ • (-ContinuousLinearMap.id ℝ ℂ) +
    ((-((1+t.im)^2)⁻¹) • imCLM).smulRight (s-t)

theorem harmonic_minus_deriv (s t : ℂ) (ht : t ∈ harmonicUpper) :
    HasFDerivAt (harmonicMinus s) (harmonicMinusDeriv s t) t := by
  have h := (hasDerivAt_inv (show 0 < 1+t.im from ht).ne').comp_hasFDerivAt_of_eq t
    ((imCLM.hasFDerivAt (x:=t)).const_add 1) rfl
  have e := h.smul ((hasFDerivAt_id (𝕜:=ℝ) t).const_sub s)
  simpa only [harmonicMinus,harmonicMinusDeriv,Function.comp_def,real_smul,
    imCLM_apply,id,ofReal_inv,div_eq_mul_inv,mul_comm] using e

theorem harmonic_plus_det (s : ℂ) :
    (ContinuousLinearMap.id ℝ ℂ + imCLM.smulRight s).det = 1+s.im := by
  rw [harmonic_det_complex]
  simp

theorem harmonic_minus_det (s t : ℂ) (ht : t ∈ harmonicUpper) :
    (harmonicMinusDeriv s t).det = (1+s.im)/(1+t.im)^3 := by
  have h : 0 < 1+t.im := ht
  rw [harmonic_det_complex]
  simp only [harmonicMinusDeriv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    imCLM_apply,one_im,I_im,smul_eq_mul,mul_zero,mul_one,zero_smul,add_zero,add_im,smul_im,
    smul_re,neg_re,neg_im,sub_im,one_re]
  field_simp
  ring

theorem harmonic_upper_meas : MeasurableSet harmonicUpper :=
  (isOpen_lt continuous_const (continuous_const.add Complex.continuous_im)).measurableSet

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem harmonic_plus_integral (s : ℂ) (hs : s ∈ harmonicUpper) (f : ℂ → X) :
    (∫ t in harmonicUpper, (1+t.im)⁻¹ • f (harmonicPlus s t)) =
      ∫ t in harmonicUpper, (1+t.im)⁻¹ • f t := by
  have hb := harmonic_plus_bij s hs
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume harmonic_upper_meas
    (fun t _ => (harmonic_plus_deriv s t).hasFDerivWithinAt) hb.injOn
    (fun t => (1+t.im)⁻¹ • f t)
  rw [hb.image_eq] at e
  refine Eq.trans ?_ e.symm
  apply setIntegral_congr_fun harmonic_upper_meas
  intro t _
  have hp : 0 < 1+s.im := hs
  dsimp only
  rw [harmonic_plus_det,abs_of_pos hp,harmonic_plus_ht,smul_smul,mul_inv,
    mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]

theorem harmonic_minus_integral (s : ℂ) (hs : s ∈ harmonicUpper) (f : ℂ → X) :
    (∫ t in harmonicUpper, (1+t.im)⁻¹ • f (harmonicMinus s t)) =
      (1+s.im) • ∫ t in harmonicUpper, ((1+t.im)^2)⁻¹ • f t := by
  have hb := harmonic_minus_bij s hs
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume harmonic_upper_meas
    (fun t ht => (harmonic_minus_deriv s t ht).hasFDerivWithinAt) hb.injOn
    (fun t => ((1+t.im)^2)⁻¹ • f t)
  rw [hb.image_eq] at e
  rw [e,← integral_smul]
  apply setIntegral_congr_fun harmonic_upper_meas
  intro t ht
  have hp : 0 < 1+s.im := hs
  have hq : 0 < 1+t.im := ht
  dsimp only
  rw [harmonic_minus_det s t ht,abs_of_pos (div_pos hp (pow_pos hq 3)),harmonic_minus_ht s t ht,
    smul_smul,smul_smul]
  congr 1
  field_simp
  ring

theorem harmonic_plus_integrable (s : ℂ) (hs : s ∈ harmonicUpper) (f : ℂ → X) :
    IntegrableOn (fun t => (1+t.im)⁻¹ • f (harmonicPlus s t)) harmonicUpper ↔
    IntegrableOn (fun t => (1+t.im)⁻¹ • f t) harmonicUpper := by
  have hb := harmonic_plus_bij s hs
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume harmonic_upper_meas
    (fun t _ => (harmonic_plus_deriv s t).hasFDerivWithinAt) hb.injOn
    (fun t => (1+t.im)⁻¹ • f t)
  rw [hb.image_eq] at e
  rw [e]
  apply integrableOn_congr_fun _ harmonic_upper_meas
  intro t _
  dsimp only
  have hp : 0 < 1+s.im := hs
  rw [harmonic_plus_det,abs_of_pos hp,harmonic_plus_ht,smul_smul,mul_inv,
    mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]

theorem harmonic_minus_integrable (s : ℂ) (hs : s ∈ harmonicUpper) (f : ℂ → X)
    (hf : IntegrableOn (fun t => ((1+t.im)^2)⁻¹ • f t) harmonicUpper) :
    IntegrableOn (fun t => (1+t.im)⁻¹ • f (harmonicMinus s t)) harmonicUpper := by
  have hb := harmonic_minus_bij s hs
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume harmonic_upper_meas
    (fun t ht => (harmonic_minus_deriv s t ht).hasFDerivWithinAt) hb.injOn
    (fun t => ((1+t.im)^2)⁻¹ • f t)
  rw [hb.image_eq] at e
  apply IntegrableOn.congr_fun ((e.mp hf).smul (1+s.im)) _ harmonic_upper_meas
  intro t ht
  simp only [Pi.smul_apply]
  have hp : 0 < 1+s.im := hs
  have hq : 0 < 1+t.im := ht
  rw [harmonic_minus_det s t ht,abs_of_pos (div_pos hp (pow_pos hq 3)),harmonic_minus_ht s t ht,
    smul_smul,smul_smul]
  congr 1
  field_simp
  ring

/-- Averaging on the acting coordinates. Only the forward kernel needs
an integrability estimate. In the real chart A acts by affine translation
on the left and rotation on the right, B by the two inverse factors. -/
theorem harmonic_orbit_fubini [CompleteSpace X]
    {G T : Type} [MeasurableSpace G] [MeasurableSpace T]
    (μ : Measure G) (ν : Measure T) [SFinite μ] [SFinite ν]
    (A B : T → G → G) (inv : ∀ t g, A t (B t g) = g)
    (pres : ∀ t, MeasurePreserving (B t) μ μ)
    (emb : ∀ t, MeasurableEmbedding (B t))
    (d : T → ℝ) (h : G → ℝ) (f : G → X)
    (hi : Integrable (fun p : G × T => (d p.2 * h (A p.2 p.1)) • f p.1) (μ.prod ν))
    (hm : AEStronglyMeasurable (fun p : G × T =>
      h p.1 • d p.2 • f (B p.2 p.1)) (μ.prod ν)) :
    (∫ g, (∫ t, d t * h (A t g) ∂ν) • f g ∂μ) =
      ∫ g, h g • (∫ t, d t • f (B t g) ∂ν) ∂μ := by
  let U := fun p : G × T => (d p.2 * h (A p.2 p.1)) • f p.1
  let V := fun p : G × T => h p.1 • d p.2 • f (B p.2 p.1)
  have e (t) (g) : V (g,t) = U (B t g,t) := by
    simp only [V,U,inv,smul_smul,mul_comm]
  have hi' : Integrable V (μ.prod ν) := by
    obtain ⟨hf,hg⟩ := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
    refine (integrable_prod_iff' hm).mpr ⟨?_,?_⟩
    · filter_upwards [hf] with t ht
      change Integrable (fun g => V (g,t)) μ
      simp only [e]
      exact ((pres t).integrable_comp_emb (emb t) (g:=fun g => U (g,t))).mpr ht
    refine hg.congr ?_
    filter_upwards with t
    change (∫ g, ‖U (g,t)‖ ∂μ) = ∫ g, ‖V (g,t)‖ ∂μ
    simp only [e]
    exact ((pres t).integral_comp (emb t) (fun g => ‖U (g,t)‖)).symm
  have eq : (∫ p, U p ∂μ.prod ν) = ∫ p, V p ∂μ.prod ν := by
    rw [integral_prod_symm _ hi,integral_prod_symm _ hi']
    apply integral_congr_ae
    filter_upwards with t
    change (∫ g, U (g,t) ∂μ) = ∫ g, V (g,t) ∂μ
    simp only [e]
    exact ((pres t).integral_comp (emb t) (fun g => U (g,t))).symm
  rw [integral_prod _ hi,integral_prod _ hi'] at eq
  simpa only [U,V,integral_smul_const,integral_smul] using eq

end QuadraticTwists.Hilbert.Hecke
