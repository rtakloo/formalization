import HilbertHarmonicAxisHolomorphic

/-! §22, v1 lines 5094–5095. Control the classical Fourier coefficients
of the rational twist by a small-height estimate. The frequency is i+1,
and the Cauchy circle at height 1/(i+1) costs only exp(2π). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Filter Function.Periodic Metric Set
open scoped NNReal

theorem harmonic_q_cauchy (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ (cuspFunction 1 f) (ball 0 1))
    (i : ℕ) {R B : ℝ} (hp : 0 < R) (hr : R < 1)
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖cuspFunction 1 f w‖ ≤ B) :
    ‖harmonicQCoefficient f i‖ ≤ B * R⁻¹ ^ (i+1) := by
  let F := cuspFunction 1 f
  let r : ℝ≥0 := ⟨R,hp.le⟩
  have hc : DifferentiableOn ℂ F (closedBall 0 r) :=
    hd.mono (closedBall_subset_ball hr)
  have h := hc.hasFPowerSeriesOnBall (show 0 < r from hp)
  have e := h.hasFPowerSeriesAt.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have b := norm_cauchyPowerSeries_le F 0 r (i+1)
  rw [e, FormalMultilinearSeries.ofScalars_norm] at b
  have ht : Continuous (fun t : ℝ => ‖F (circleMap 0 R t)‖) := by
    apply Continuous.norm
    apply hc.continuousOn.comp_continuous (continuous_circleMap 0 R)
    intro t
    exact sphere_subset_closedBall (circleMap_mem_sphere 0 hp.le t)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 2*Real.pi by positivity)
    (ht.intervalIntegrable _ _) intervalIntegrable_const
    (fun t _ => hb (circleMap 0 R t) (by rw [norm_circleMap_zero,abs_of_pos hp]))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ (2*Real.pi)⁻¹ by positivity)
  rw [inv_mul_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)] at hm
  change ‖(↑(i+1).factorial:ℂ)⁻¹ * iteratedDeriv (i+1) F 0‖ ≤ _
  rw [mul_comm, ← div_eq_mul_inv]
  rw [show (r:ℝ) = R from rfl,abs_of_pos hp] at b
  exact b.trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem harmonic_q_polynomial (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter (comap Complex.im atTop) f) (d : ℕ)
    (bound : ∃ C : ℝ, ∀ i : ℕ, ∀ z : ℂ, z.im = ((i:ℝ)+1)⁻¹ → |z.re| ≤ 1 →
      ‖f z‖ ≤ C * ((i:ℝ)+1)^d) :
    ∃ C : ℝ, ∀ i : ℕ, ‖harmonicQCoefficient f i‖ ≤ C * ((i:ℝ)+1)^d := by
  obtain ⟨C,hC⟩ := bound
  refine ⟨C * Real.exp (2*Real.pi),fun i => ?_⟩
  let m := (i:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  let R := Real.exp (-(2*Real.pi)/m)
  have hp : 0 < R := Real.exp_pos _
  have hr : R < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hm)
  have eq : R⁻¹ ^ (i+1) = Real.exp (2*Real.pi) := by
    unfold R
    rw [← Real.exp_neg,← Real.exp_nat_mul]
    congr 1
    push_cast
    change m * _ = _
    field_simp
  have hb (w : ℂ) (hw : ‖w‖ = R) : ‖cuspFunction 1 f w‖ ≤ C * m ^ d := by
    have hn : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hp)
    rw [cuspFunction_eq_of_nonzero 1 f hn]
    let z := invQParam 1 w
    have hy : z.im = m⁻¹ := by
      rw [show z = invQParam 1 w from rfl,im_invQParam,hw,show R = Real.exp (-(2*Real.pi)/m) from rfl,Real.log_exp]
      field_simp [Real.pi_ne_zero]
    let u := z - (↑⌊z.re⌋:ℂ)*1
    have hu : u.im = m⁻¹ := by simp [u,hy]
    have hx : |u.re| ≤ 1 := by
      have h : u.re = Int.fract z.re := by simp only [u,mul_one,sub_re,Complex.intCast_re,Int.fract]
      rw [h,abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have h := hC i u hu hx
    rw [show f u = f z from per.sub_int_mul_eq _] at h
    exact h
  have h := harmonic_q_cauchy f (harmonic_q_hol f per hol hz) i hp hr hb
  rw [eq] at h
  exact h.trans_eq (by unfold m; ring)

end QuadraticTwists.Hilbert.Hecke
