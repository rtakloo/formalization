import HilbertTTExteriorIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! §27, v1 lines 6058–6080. Replace the ray rotation by analytic
continuation in the open right half-plane. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 700000

def ttIntDen (z : ℂ) (s : ℝ) := 1 + z * (↑(cosh s - 1) : ℂ)
def ttIntKernel (h : ℕ) (z : ℂ) (s : ℝ) := ((ttIntDen z s)^h)⁻¹
def ttIntJ (h : ℕ) (z : ℂ) := ∫ s in Ioi (0:ℝ), ttIntKernel h z s
def ttIntD (h : ℕ) (z : ℂ) (s : ℝ) :=
  -(h:ℂ) * ((↑(cosh s - 1) : ℂ) / ttIntDen z s) * ttIntKernel h z s

variable {a : ℝ} {z : ℂ} {h : ℕ}
theorem tt_int_lower (hz : 0 < z.re) (s : ℝ) :
    1 ≤ ‖ttIntDen z s‖ ∧ 1 + z.re * (cosh s - 1) ≤ ‖ttIntDen z s‖ := by
  have he : 1 + z.re * (cosh s - 1) ≤ ‖ttIntDen z s‖ := by
    simpa [ttIntDen] using Complex.re_le_norm (ttIntDen z s)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hz.le (sub_nonneg.mpr (one_le_cosh s)))).trans he,he⟩

theorem tt_int_ne (hz : 0 < z.re) (s : ℝ) : ttIntDen z s ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (tt_int_lower hz s).1)

theorem tt_int_major (ha : 0 < a) (ha' : a ≤ 1) (hz : a ≤ z.re) (hh : 0 < h) (s : ℝ) :
    ‖ttIntKernel h z s‖ ≤ 2 / a * exp (-s) := by
  obtain ⟨hl,hr⟩ := tt_int_lower (ha.trans_le hz) s
  have hu := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (one_le_cosh s))
  have he : a * exp s / 2 ≤ ‖ttIntDen z s‖ := by
    rw [cosh_eq] at hu hr
    linarith [mul_pos ha (exp_pos (-s))]
  rw [ttIntKernel,norm_inv,norm_pow,exp_neg]
  refine (inv_anti₀ (by positivity) (he.trans (le_self_pow₀ hl hh.ne'))).trans_eq ?_
  field_simp

theorem tt_int_cont (h : ℕ) (hz : 0 < z.re) : Continuous (ttIntKernel h z) := by
  unfold ttIntKernel
  exact Continuous.inv₀ (by unfold ttIntDen; fun_prop) (fun s => pow_ne_zero _ (tt_int_ne hz s))

theorem tt_int_integrable (hh : 0 < h) (hz : 0 < z.re) :
    IntegrableOn (ttIntKernel h z) (Ioi 0) := by
  exact ((integrableOn_exp_neg_Ioi 0).const_mul (2 / min z.re 1)).mono'
    (tt_int_cont h hz).aestronglyMeasurable (Eventually.of_forall
      (tt_int_major (lt_min hz zero_lt_one) (min_le_right _ _) (min_le_left _ _) hh))

theorem tt_int_diff (hh : 0 < h) (hz : 0 < z.re) (s : ℝ) :
    HasDerivAt (fun c => ttIntKernel h c s) (ttIntD h z s) z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hn := tt_int_ne hz s
  have hd : HasDerivAt (fun c => ttIntDen c s) (↑(cosh s - 1) : ℂ) z := by
    simpa [ttIntDen] using (((hasDerivAt_id' z).mul_const (↑(cosh s-1) : ℂ)).const_add 1)
  convert (hd.pow (k+1)).inv (pow_ne_zero _ hn) using 1
  unfold ttIntD ttIntKernel
  rw [Nat.add_sub_cancel,pow_succ]
  field_simp
  ring

theorem tt_int_dmajor (ha : 0 < a) (ha' : a ≤ 1) (hz : a ≤ z.re) (hh : 0 < h) (s : ℝ) :
    ‖ttIntD h z s‖ ≤ h * a⁻¹ * (2 / a * exp (-s)) := by
  have hp := ha.trans_le hz
  have hr : (cosh s - 1) / ‖ttIntDen z s‖ ≤ a⁻¹ := by
    rw [div_le_iff₀ (norm_pos_iff.mpr (tt_int_ne hp s)),← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
    linarith [(tt_int_lower hp s).2,mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (one_le_cosh s))]
  rw [ttIntD,norm_mul,norm_mul,norm_neg,Complex.norm_natCast,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (one_le_cosh s))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) (tt_int_major ha ha' hz hh s)
    (norm_nonneg _) (by positivity)

theorem tt_int_holomorphic (hh : 0 < h) (hz : 0 < z.re) :
    HasDerivAt (ttIntJ h) (∫ s in Ioi (0:ℝ), ttIntD h z s) z := by
  let a := min (z.re/2) 1
  have hp : 0 < a := lt_min (half_pos hz) zero_lt_one
  have hl (w : ℂ) (hw : w ∈ Metric.ball z a) : a ≤ w.re := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have hr := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at hr
    linarith [(abs_le.mp hr).1,show a ≤ z.re/2 from min_le_left _ _]
  have hm : Continuous (ttIntD h z) := by
    unfold ttIntD
    apply Continuous.mul _ (tt_int_cont h hz)
    apply Continuous.mul continuous_const
    exact Continuous.div (by fun_prop) (by unfold ttIntDen; fun_prop) (tt_int_ne hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=ttIntKernel h)
    (F':=ttIntD h) hp ?_ (tt_int_integrable hh hz) hm.aestronglyMeasurable ?_
    (((integrableOn_exp_neg_Ioi 0).const_mul (2/a)).const_mul ((h:ℝ)*a⁻¹)) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hp] with w hw
    exact (tt_int_cont h (hp.trans_le (hl w hw))).aestronglyMeasurable
  · exact Eventually.of_forall fun s w hw => tt_int_dmajor hp (min_le_right _ _) (hl w hw) hh s
  · exact Eventually.of_forall fun s w hw => tt_int_diff hh (hp.trans_le (hl w hw)) s

theorem tt_int_beta (hh : 0 < h) (hz : 0 < z.re) : ttIntJ h z = ttBeta h z := by
  let U := {c : ℂ | 0 < c.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : DifferentiableOn ℂ (ttIntJ h) U := fun _ hc =>
    (tt_int_holomorphic hh hc).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ (ttBeta h) U := fun _ hc =>
    (tt_beta_derivative h hh hc).2.differentiableAt.differentiableWithinAt
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ) ∈ U from by simp [U]) ?_ hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := 1 + ε/2
  have ht : 1 < t := lt_add_of_pos_right _ (half_pos hε)
  refine ⟨(t:ℂ),⟨?_,?_⟩,?_⟩
  · change ttIntJ h t = ttBeta h t
    rw [tt_beta_cosh h (zero_lt_one.trans ht),← integral_complex_ofReal]
    simp [ttIntJ,ttIntKernel,ttIntDen]
  · simpa using ht.ne'
  rw [dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr ht)]
  unfold t
  linarith

def ttIntC (θ : ℝ) := Complex.I * (sin θ : ℂ) * Complex.exp (-(θ:ℂ) * Complex.I)

theorem tt_int_real (θ : ℝ) : (ttIntC θ).re = sin θ ^ 2 := by
  rw [ttIntC,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.add_re,
    Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem tt_int_factor (θ s : ℝ) :
    (cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cosh s : ℂ) =
      Complex.exp ((θ:ℂ) * Complex.I) * ttIntDen (ttIntC θ) s := by
  have he := Complex.exp_ne_zero ((θ:ℂ) * Complex.I)
  rw [ttIntDen,ttIntC,neg_mul,Complex.exp_neg,Complex.ofReal_sub,Complex.ofReal_one]
  have hu : Complex.exp ((θ:ℂ) * Complex.I) = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I :=
    by rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  field_simp
  simp only [Complex.ofReal_cos,Complex.ofReal_sin] at hu
  linear_combination -hu

theorem tt_interior_integral (hh : 0 < h) {θ : ℝ} (ht : 0 < sin θ) :
    (∫ s : ℝ, (((cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cosh s : ℂ))^h)⁻¹) =
      2 * Complex.exp (-(h:ℂ) * θ * Complex.I) * ttBeta h (ttIntC θ) := by
  have hz : 0 < (ttIntC θ).re := by rw [tt_int_real]; positivity
  let f := fun s : ℝ => (((cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cosh s : ℂ))^h)⁻¹
  have he : (∫ s : ℝ, f s) = 2 * ∫ s in Ioi (0:ℝ), f s := by
    have hi : IntegrableOn f (Ioi 0) := by
      unfold f
      simp_rw [tt_int_factor,mul_pow,mul_inv]
      exact (tt_int_integrable hh hz).const_mul _
    have hn : IntegrableOn f (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp only [Function.comp_def,f,cosh_neg,neg_preimage,neg_Iic,neg_zero]
      exact integrableOn_Ici_iff_integrableOn_Ioi.mpr hi
    have eq := integral_comp_neg_Iic 0 f
    simp only [f,cosh_neg,neg_zero] at eq
    rw [two_mul,← integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) (show Integrable f volume by
      have u := hn.union hi
      rwa [Iic_union_Ioi,integrableOn_univ] at u),compl_Ioi]
    exact congrArg (fun b => (∫ s in Ioi (0:ℝ), f s) + b) eq
  change (∫ s : ℝ, f s) = _
  rw [he,← tt_int_beta hh hz,ttIntJ]
  unfold f ttIntKernel
  simp_rw [tt_int_factor,mul_pow,mul_inv,integral_const_mul]
  rw [neg_mul,neg_mul,mul_assoc (h:ℂ),Complex.exp_neg,Complex.exp_nat_mul,mul_assoc]

end QuadraticTwists.Hilbert.Hecke
