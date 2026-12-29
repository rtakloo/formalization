import HilbertMixedRealMass
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §25, lines 5685–5694. Evaluate the positive Fourier coefficient
by inversion of a half-line exponential times a monomial. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
set_option maxHeartbeats 1000000

def wtLaplace (n : ℕ) (b : ℂ) (x : ℝ) := (x:ℂ)^n * exp (-b*x)

theorem wt_laplace_norm (n : ℕ) (b : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖wtLaplace n b x‖ = x^(n:ℝ) * Real.exp (-b.re*x) := by
  simp [wtLaplace,norm_mul,norm_pow,norm_exp,Real.norm_of_nonneg hx,abs_of_nonneg hx]

theorem wt_laplace_int (n : ℕ) {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (wtLaplace n b) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1 < (n:ℝ))
    (le_refl (1:ℝ)) hb
  simp only [Real.rpow_one] at h
  refine Integrable.mono' h ((by unfold wtLaplace; fun_prop : Continuous (wtLaplace n b)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (wt_laplace_norm n b x (mem_Ioi.mp hx).le).le

theorem wt_laplace_integral (n : ℕ) {b : ℂ} (hb : 0 < b.re) :
    (∫ x in Ioi (0:ℝ), wtLaplace n b x) = (n.factorial:ℂ)/b^(n+1) := by
  have hn : b ≠ 0 := fun h => by simp [h] at hb
  induction n with
  | zero =>
    simp only [wtLaplace,pow_zero,one_mul]
    rw [integral_exp_mul_complex_Ioi (show (-b).re < 0 by simpa)]
    simp
  | succ n ih =>
    let d := fun x => ((n:ℂ)+1) * wtLaplace n b x - b * wtLaplace (n+1) b x
    have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt (wtLaplace (n+1) b) (d x) x := by
      have hx := hasDerivAt_id' (x:ℂ)
      have h := ((hx.pow (n+1)).mul ((hx.const_mul (-b)).cexp)).comp_ofReal
      convert h using 1
      simp [d,wtLaplace]
      ring
    have hi := (wt_laplace_int n hb).const_mul ((n:ℂ)+1)
    have hj := (wt_laplace_int (n+1) hb).const_mul b
    have ht : Tendsto (wtLaplace (n+1) b) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+1:ℕ):ℝ) b.re hb).congr'
        ((eventually_ge_atTop (0:ℝ)).mono fun x hx => (wt_laplace_norm _ _ x hx).symm)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.sub hj) ht
    unfold d at h
    rw [integral_sub hi hj, integral_const_mul,integral_const_mul,ih,
      show wtLaplace (n+1) b 0 = 0 by simp [wtLaplace],sub_zero,sub_eq_zero] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ b (n+1),
      div_mul_eq_div_div, mul_div_assoc, h, mul_div_cancel_left₀ _ hn]


def wtFourierInput (n : ℕ) (a : ℂ) (t : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun y => freq^(n+1)/(n.factorial:ℂ) * wtLaplace n (freq*a) y) t

theorem wt_rate_pos {a : ℂ} (ha : 0 < a.re) : 0 < (freq*a).re := by
  simp [freq]
  positivity

theorem wt_transform (n : ℕ) {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    𝓕 (wtFourierInput n a) x = 1 / (a+x*I)^(n+1) := by
  have hp : 0 < (freq*(a+x*I)).re := wt_rate_pos (by simpa)
  have h (t : ℝ) :
      exp (↑(-2 * Real.pi * t * x) * I) • wtFourierInput n a t =
      (Ioi (0:ℝ)).indicator (fun y => freq^(n+1)/(n.factorial:ℂ) *
        wtLaplace n (freq*(a+x*I)) y) t := by
    unfold wtFourierInput
    by_cases ht : t ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem ht,indicator_of_mem ht,smul_eq_mul]
      unfold wtLaplace
      rw [mul_left_comm,mul_left_comm (exp _) ((t:ℂ)^n),← exp_add]
      unfold freq
      push_cast
      ring_nf
    rw [indicator_of_not_mem ht,indicator_of_not_mem ht,smul_zero]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,wt_laplace_integral n hp,mul_pow]
  have hq : freq ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hn : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm,mul_comm _ (n.factorial:ℂ),← mul_assoc]
  simpa only [mul_one] using mul_div_mul_left (1:ℂ) ((a+x*I)^(n+1))
    (mul_ne_zero hn (pow_ne_zero (n+1) hq))


theorem wt_transform_int (n : ℕ) (hn : 1 ≤ n) {a : ℂ} (ha : 0 < a.re) :
    Integrable (𝓕 (wtFourierInput n a)) := by
  have hi := ((integrable_comp_mul_left_iff (mixedShape n) (inv_ne_zero ha.ne')).mpr
    (mixed_shape_integrable n hn)).comp_add_right a.im
  have hm : Continuous (𝓕 (wtFourierInput n a)) := by
    simp_rw [show 𝓕 (wtFourierInput n a) = fun x : ℝ => 1 / (a+x*I)^(n+1) from
      funext (wt_transform n ha)]
    apply continuous_const.div (by fun_prop)
    intro x
    apply pow_ne_zero
    have h : 0 < (a+x*I).re := by simpa
    exact fun he => by simp [he] at h
  apply (hi.const_mul (1/a.re^(n+1))).mono' hm.aestronglyMeasurable
  filter_upwards with x
  have he : a + x*I = (a.re:ℂ)*(1+((a.re⁻¹*(x+a.im):ℝ):ℂ)*I) := by
    rw [ofReal_mul,ofReal_inv,mul_add,mul_one,← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'),one_mul,ofReal_add]
    linear_combination -(Complex.re_add_im a)
  rw [wt_transform n ha x,norm_div,norm_one,norm_pow,he,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos ha,mul_pow]
  unfold mixedShape
  exact le_of_eq (by ring)

theorem real_fourier_one : FourierOne := by
  intro n hn a ha
  have hi : Integrable (wtFourierInput n a) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((wt_laplace_int n (wt_rate_pos ha)).const_mul _)
  have hc : ContinuousAt (wtFourierInput n a) 1 := by
    apply ContinuousAt.congr (f := fun y => freq^(n+1)/(n.factorial:ℂ) * wtLaplace n (freq*a) y)
    · unfold wtLaplace
      fun_prop
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with y hy
    exact (indicator_of_mem hy (fun t => freq^(n+1)/(n.factorial:ℂ) * wtLaplace n (freq*a) t)).symm
  have hinv := hi.fourier_inversion (wt_transform_int n hn ha) hc
  have hval : wtFourierInput n a 1 = gammaOne n a := by
    rw [wtFourierInput,indicator_of_mem (mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))]
    simp [wtLaplace,gammaOne]
  rw [Real.fourierIntegralInv_eq',hval] at hinv
  refine Eq.trans ?_ hinv
  apply integral_congr_ae
  filter_upwards with x
  simp [wt_transform n ha,smul_eq_mul,real_inner_self_eq_norm_sq,charOne,freq,div_eq_mul_inv]

end QuadraticTwists.Hilbert.Hecke
