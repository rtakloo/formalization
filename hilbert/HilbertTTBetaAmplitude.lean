import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §27, v1 lines 6065–6094. On the positive axis the first
root is real and the reciprocal second root is the principal
complex power of exponent -1/2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 350000

def ttBetaMajor (h : ℕ) (v : ℝ) := (1 + h*v)⁻¹ / √v

theorem tt_beta_major (h : ℕ) (hh : 0 < h) :
    IntegrableOn (ttBetaMajor h) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), ttBetaMajor h v) = π / √h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hs := Real.sqrt_pos.mpr hp
  let f := fun t : ℝ => (1+t^2)⁻¹
  have he : (fun x : ℝ => (|(2:ℝ)| * x ^ ((2:ℝ)-1)) • ttBetaMajor h (x ^ (2:ℝ))) =ᵐ[
      volume.restrict (Ioi 0)] fun x => 2 * f (√h * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    simp only [ttBetaMajor,f,abs_of_pos (show (0:ℝ)<2 by norm_num),show (2:ℝ)-1=1 by norm_num,
      Real.rpow_one,Real.rpow_two,Real.sqrt_sq hx.le,smul_eq_mul,mul_pow,Real.sq_sqrt hp.le]
    field_simp; ring
  constructor
  · rw [← integrableOn_Ioi_comp_rpow_iff _ (two_ne_zero (α:=ℝ))]
    have hi := (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr
      integrable_inv_one_add_sq.integrableOn
    exact (hi.const_mul 2).congr he.symm
  rw [← integral_comp_rpow_Ioi _ (two_ne_zero (α:=ℝ)), integral_congr_ae he,
    integral_const_mul, integral_comp_mul_left_Ioi f 0 hs,mul_zero,smul_eq_mul]
  unfold f
  rw [integral_Ioi_inv_one_add_sq,arctan_zero]
  ring

def ttBetaKernel (h : ℕ) (c : ℂ) (v : ℝ) : ℂ :=
  (↑(((1+v)^h)⁻¹ / √v) : ℂ) * ((v:ℂ)+2*c) ^ (↑(-(1/2:ℝ)) : ℂ)

def ttBeta (h : ℕ) (c : ℂ) := ∫ v in Ioi (0:ℝ), ttBetaKernel h c v

theorem tt_beta_axis {v : ℝ} (hv : 0 < v) {c : ℂ} (hc : 0 < c.re) :
    ((v:ℂ)+2*c) ∈ Complex.slitPlane ∧ 2*‖c‖ ≤ ‖(v:ℂ)+2*c‖ := by
  refine ⟨Or.inl (by simp; linarith),?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith

theorem tt_beta_bound (h : ℕ) {c : ℂ} (hc : 0 < c.re) {v : ℝ} (hv : 0 < v) :
    ‖ttBetaKernel h c v‖ ≤ ttBetaMajor h v / √‖c‖ := by
  have h0 : c ≠ 0 := by intro e; simp [e] at hc
  have he := (tt_beta_axis hv hc).2
  have hn : ‖c‖ ≤ ‖(v:ℂ)+2*c‖ := by linarith [norm_nonneg c]
  rw [ttBetaKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_cpow_real,Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  unfold ttBetaMajor
  gcongr
  exact one_add_mul_le_pow (by linarith) h

theorem tt_beta_meas (h : ℕ) {c : ℂ} (hc : 0 < c.re) :
    AEStronglyMeasurable (ttBetaKernel h c) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro v hv
  change 0 < v at hv
  apply ContinuousAt.continuousWithinAt
  unfold ttBetaKernel
  refine ContinuousAt.mul ?_ ((continuousAt_cpow_const (tt_beta_axis hv hc).1).comp (f:=fun t : ℝ => (t:ℂ)+2*c) ?_)
  · fun_prop (disch := positivity)
  · fun_prop

theorem tt_beta_integrable (h : ℕ) (hh : 0 < h) {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (ttBetaKernel h c) (Ioi 0) := by
  exact (((tt_beta_major h hh).1).div_const (√‖c‖)).mono' (tt_beta_meas h hc)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv => tt_beta_bound h hc hv)

theorem tt_beta_amplitude (h : ℕ) (hh : 0 < h) {c : ℂ} (hc : 0 < c.re) :
    ‖ttBeta h c‖ ≤ π / √((h:ℝ)*‖c‖) := by
  have he := norm_integral_le_of_norm_le (((tt_beta_major h hh).1).div_const (√‖c‖))
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => tt_beta_bound h hc hv)
  rw [integral_div,(tt_beta_major h hh).2,div_div] at he
  rw [Real.sqrt_mul (by positivity)]
  exact he

def ttBetaD (h : ℕ) (c : ℂ) (v : ℝ) := -ttBetaKernel h c v / ((v:ℂ)+2*c)

theorem tt_beta_diff (h : ℕ) {c : ℂ} (hc : 0 < c.re) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun z => ttBetaKernel h z v) (ttBetaD h c v) c := by
  have hd := (((hasDerivAt_id' c).const_mul 2).const_add (v:ℂ)).cpow_const
    (c:= (↑(-(1/2:ℝ)) : ℂ)) (tt_beta_axis hv hc).1
  unfold ttBetaD ttBetaKernel
  convert hd.const_mul (↑(((1+v)^h)⁻¹ / √v) : ℂ) using 1
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero (tt_beta_axis hv hc).1),Complex.cpow_one]
  push_cast
  ring

theorem tt_beta_derivative (h : ℕ) (hh : 0 < h) {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (ttBetaD h c) (Ioi 0) ∧
      HasDerivAt (ttBeta h) (∫ v in Ioi (0:ℝ), ttBetaD h c v) c := by
  have h0 : c ≠ 0 := by intro e; simp [e] at hc
  let ε := c.re/2
  have hp : 0 < ε := half_pos hc
  have hz (z : ℂ) (h : z ∈ Metric.ball c ε) : 0 < z.re ∧ ‖c‖/2 ≤ ‖z‖ := by
    rw [Metric.mem_ball,dist_eq_norm] at h
    have hr := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re] at hr
    unfold ε at h
    constructor
    · linarith [(abs_le.mp hr).1]
    · linarith [Complex.re_le_norm c,norm_sub_norm_le c z,norm_sub_rev c z]
  have hm : AEStronglyMeasurable (ttBetaD h c) (volume.restrict (Ioi 0)) := by
    unfold ttBetaD
    exact ((tt_beta_meas h hc).aemeasurable.neg.div (by fun_prop : Measurable (fun v : ℝ => (v:ℂ)+2*c)).aemeasurable).aestronglyMeasurable
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=ttBetaKernel h)
    (F':=ttBetaD h) hp ?_ (tt_beta_integrable h hh hc) hm ?_
    (((tt_beta_major h hh).1.div_const (√(‖c‖/2))).div_const ‖c‖) ?_
  · filter_upwards [Metric.ball_mem_nhds c hp] with z h
    exact tt_beta_meas _ (hz z h).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro z hball
    obtain ⟨hr,hn⟩ := hz z hball
    have he : ‖c‖ ≤ ‖(v:ℂ)+2*z‖ := by linarith [(tt_beta_axis hv hr).2]
    change 0 < v at hv
    simp only [ttBetaD,norm_div,norm_neg]
    apply div_le_div₀ (by unfold ttBetaMajor; positivity) _ (by positivity) he
    exact (tt_beta_bound h hr hv).trans (by unfold ttBetaMajor; gcongr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact fun z hball => tt_beta_diff h (hz z hball).1 hv

theorem tt_beta_qamp (h : ℕ) (hh : 0 < h) {c : ℂ} (hc : 0 < c.re) :
    ‖ttBeta h c‖ + ‖c * deriv (ttBeta h) c‖ ≤ 2 * π / √((h:ℝ)*‖c‖) := by
  have h0 : c ≠ 0 := by intro e; simp [e] at hc
  have he := (tt_beta_derivative h hh hc).2.deriv
  rw [he,← integral_const_mul,mul_div_assoc,two_mul]
  apply add_le_add (tt_beta_amplitude h hh hc)
  have hb : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)),
      ‖c * ttBetaD h c v‖ ≤ ttBetaMajor h v / √‖c‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hn : ‖c‖ ≤ ‖(v:ℂ)+2*c‖ := by linarith [(tt_beta_axis hv hc).2,norm_nonneg c]
    rw [ttBetaD,norm_mul,norm_div,norm_neg,← mul_div_assoc]
    refine le_trans ?_ (tt_beta_bound h hc hv)
    exact (div_le_iff₀ ((norm_pos_iff.mpr h0).trans_le hn)).mpr
      (by rw [mul_comm]; gcongr)
  have hq := norm_integral_le_of_norm_le ((tt_beta_major h hh).1.div_const (√‖c‖)) hb
  rw [integral_div,(tt_beta_major h hh).2,div_div,← Real.sqrt_mul (by positivity)] at hq
  exact hq

end QuadraticTwists.Hilbert.Hecke
