import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# §24, TeX lines 5522–5529. The real formal-degree moment recurrence

The projector convention at lines 5474–5487 uses a single Haar
normalization for all weights. Differentiate two translation laws
under the integral and add the identities. Where the radial variable
is zero no relation between the two coordinates is needed.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
set_option maxHeartbeats 1200000

def degreeFactor (k : ℕ) (r x t : ℝ) :=
  (x*(1+t^2)+(2-r)*t)*(1-t^2)^k/(1+2*x*t+(1-r)*t^2)^(k+1)

def degreeSlope (k : ℕ) (r x t : ℝ) : ℝ :=
  let p := x*(1+t^2)+(2-r)*t
  let u := 1-t^2
  let q := 1+2*x*t+(1-r)*t^2
  let dp := x*(2*t)+(2-r)
  let du := (k:ℝ)*u^(k-1)*(-(2*t))
  let dq := ((k+1:ℕ):ℝ)*q^k*(2*x+(1-r)*(2*t))
  ((dp*u^k+p*du)*q^(k+1)-p*u^k*dq)/(q^(k+1))^2

theorem degree_den_pos {r x t : ℝ} (hr : r ≤ 1) (hx : |x| ≤ 1) (ht : |t| ≤ 1/4) :
    0 < 1 + 2*x*t + (1-r)*t^2 := by
  have h : |x*t| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg t)).trans (by simpa using ht)
  linarith [(abs_le.mp h).1,mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg t)]

theorem degree_factor_deriv (k : ℕ) {r x t : ℝ} (hr : r ≤ 1) (hx : |x| ≤ 1)
    (ht : |t| ≤ 1/4) :
    HasDerivAt (degreeFactor k r x) (degreeSlope k r x t) t := by
  have hd := hasDerivAt_id' t
  have hs : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using hd.pow 2
  have hp : HasDerivAt (fun s : ℝ => x*(1+s^2)+(2-r)*s) (x*(2*t)+(2-r)) t := by
    simpa only [mul_one] using (((hs.const_add 1).const_mul x).add (hd.const_mul (2-r)))
  have hu := (hs.const_sub 1).pow k
  have hq : HasDerivAt (fun s : ℝ => 1+2*x*s+(1-r)*s^2) (2*x+(1-r)*(2*t)) t := by
    simpa only [mul_one] using (((hd.const_mul (2*x)).const_add 1).add (hs.const_mul (1-r)))
  exact (hp.mul hu).div (hq.pow (k+1)) (pow_ne_zero _ (degree_den_pos hr hx ht).ne')

theorem degree_factor_zero (k : ℕ) (r x : ℝ) : degreeFactor k r x 0 = x := by
  simp [degreeFactor]

theorem degree_slope_zero (k : ℕ) (r x : ℝ) :
    degreeSlope k r x 0 = 2-r-2*((k:ℝ)+1)*x^2 := by
  simp [degreeSlope]
  ring

theorem degree_slope_bound (k : ℕ) :
    ∃ B : ℝ, ∀ r x t : ℝ, 0 ≤ r → r ≤ 1 → |x| ≤ 1 → |t| ≤ 1/4 →
      ‖degreeSlope k r x t‖ ≤ B := by
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc (-1) 1 ×ˢ Set.Icc (-(1/4)) (1/4))
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn (fun p => degreeSlope k p.1 p.2.1 p.2.2) K := by
    unfold degreeSlope
    dsimp only
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    exact pow_ne_zero _ (pow_ne_zero _ (degree_den_pos hp.1.2
      (abs_le.mpr hp.2.1) (abs_le.mpr hp.2.2)).ne')
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨B,fun r x t hr hr' hx ht => hB (r,x,t) ⟨⟨hr,hr'⟩,abs_le.mp hx,abs_le.mp ht⟩⟩

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {R : G → ℝ} {X : Bool → G → ℝ}

theorem degree_power_integrable (hR : Measurable R) (hr : ∀ g, 0 ≤ R g)
    (hr' : ∀ g, R g ≤ 1) (hi : Integrable (fun g => R g ^ 2) μ)
    {k : ℕ} (hk : 2 ≤ k) : Integrable (fun g => R g ^ k) μ := by
  refine hi.mono' (hR.pow_const _).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hr g) _)]
  exact pow_le_pow_of_le_one (hr g) (hr' g) hk

theorem degree_integral_deriv {x : G → ℝ} (hR : Measurable R) (hx : Measurable x)
    (hr : ∀ g, 0 ≤ R g) (hr' : ∀ g, R g ≤ 1) (hb : ∀ g, |x g| ≤ 1)
    {k : ℕ} (hi : Integrable (fun g => R g ^ k) μ) :
    let F := fun t : ℝ => fun g => R g ^ k * degreeFactor k (R g) (x g) t
    let d := fun g => R g ^ k * (2-R g-2*((k:ℝ)+1)*x g^2)
    Integrable d μ ∧ HasDerivAt (fun t => ∫ g, F t g ∂μ) (∫ g, d g ∂μ) 0 := by
  intro F d
  let H := fun t : ℝ => fun g => R g ^ k * degreeSlope k (R g) (x g) t
  have hd : d = H 0 := by
    funext g
    simp only [d,H,degree_slope_zero]
  rw [hd]
  have hm (t : ℝ) : Measurable (F t) := by unfold F degreeFactor; fun_prop
  have hm' : Measurable (H 0) := by
    simp only [H,degree_slope_zero]
    fun_prop
  have h0 : Integrable (F 0) μ := by
    refine hi.mono' (hm 0).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    simp only [F,degree_factor_zero,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hr g) k)]
    exact mul_le_of_le_one_right (pow_nonneg (hr g) k) (hb g)
  obtain ⟨B,hB⟩ := degree_slope_bound k
  have ht (t : ℝ) (h : t ∈ Metric.ball 0 (1/4)) : |t| ≤ 1/4 := by
    simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp h).le
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=H)
    (by norm_num : (0:ℝ) < 1/4) (Eventually.of_forall fun t =>
      (hm t).aestronglyMeasurable) h0 hm'.aestronglyMeasurable ?_ (hi.mul_const B) ?_
  · refine Eventually.of_forall fun g t h => ?_
    unfold H
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (hr g) _)]
    exact mul_le_mul_of_nonneg_left (hB _ _ _ (hr g) (hr' g) (hb g) (ht t h))
      (pow_nonneg (hr g) _)
  exact Eventually.of_forall fun g t h =>
    (degree_factor_deriv k (hr' g) (hb g) (ht t h)).const_mul _

theorem degree_integral_zero {x : G → ℝ} (hR : Measurable R) (hx : Measurable x)
    (hr : ∀ g, 0 ≤ R g) (hr' : ∀ g, R g ≤ 1) (hb : ∀ g, |x g| ≤ 1)
    {k : ℕ} (hi : Integrable (fun g => R g ^ k) μ)
    (inv : ∀ t : ℝ, |t| < 1/2 →
      (∫ g, R g ^ k * degreeFactor k (R g) (x g) t ∂μ) = ∫ g, R g ^ k * x g ∂μ) :
    let d := fun g => R g ^ k * (2-R g-2*((k:ℝ)+1)*x g^2)
    Integrable d μ ∧ (∫ g, d g ∂μ) = 0 := by
  obtain ⟨ih,der⟩ := degree_integral_deriv hR hx hr hr' hb hi
  refine ⟨ih,der.unique ((hasDerivAt_const (0:ℝ) (∫ g, R g ^ k * x g ∂μ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with t ht
  exact inv t (by simpa [Metric.mem_ball,Real.dist_eq] using ht)

theorem degree_moment_step (hR : Measurable R) (hX : ∀ b, Measurable (X b))
    (hr : ∀ g, 0 ≤ R g) (hr' : ∀ g, R g ≤ 1) (hb : ∀ b g, |X b g| ≤ 1)
    (hs : ∀ g, 0 < R g → X false g ^ 2 + X true g ^ 2 = 1 - R g)
    (hi : Integrable (fun g => R g ^ 2) μ) {k : ℕ} (hk : 2 ≤ k)
    (inv : ∀ b (t : ℝ), |t| < 1/2 →
      (∫ g, R g ^ k * degreeFactor k (R g) (X b g) t ∂μ) = ∫ g, R g ^ k * X b g ∂μ) :
    (k:ℝ) * (∫ g, R g ^ (k+1) ∂μ) = ((k:ℝ)-1) * ∫ g, R g ^ k ∂μ := by
  have ik := degree_power_integrable hR hr hr' hi hk
  have ik' := degree_power_integrable hR hr hr' hi (show 2 ≤ k+1 by omega)
  let d := fun b g => R g ^ k * (2-R g-2*((k:ℝ)+1)*X b g^2)
  have hd (b : Bool) : Integrable (d b) μ ∧ (∫ g, d b g ∂μ) = 0 :=
    degree_integral_zero hR (hX b) hr hr' (hb b) ik (inv b)
  have he : (fun g => d false g + d true g) =
      fun g => 2 * ((k:ℝ) * R g ^ (k+1) - ((k:ℝ)-1)*R g^k) := by
    funext g
    unfold d
    rcases (hr g).eq_or_lt with hz|hz
    · simp [← hz,zero_pow (show k ≠ 0 by omega)]
    rw [pow_succ]
    linear_combination -2 * ((k:ℝ)+1) * R g^k * hs g hz
  have h0 : (∫ g, d false g + d true g ∂μ) = 0 := by
    rw [integral_add (hd false).1 (hd true).1,(hd false).2,(hd true).2,add_zero]
  rw [he,integral_const_mul,integral_sub (ik'.const_mul _) (ik.const_mul _),
    integral_const_mul,integral_const_mul] at h0
  linarith

/-- A single second moment determines all the moments used in the
formal degree formula. The two translations need only hold locally. -/
theorem degree_moments (hR : Measurable R) (hX : ∀ b, Measurable (X b))
    (hr : ∀ g, R g ∈ Set.Icc (0:ℝ) 1) (hb : ∀ b g, |X b g| ≤ 1)
    (hs : ∀ g, R g ≠ 0 → X false g ^ 2 + X true g ^ 2 = 1 - R g)
    (hi : Integrable (fun g => R g ^ 2) μ)
    (inv : ∀ k : ℕ, 2 ≤ k → ∀ b (t : ℝ), |t| < 1/2 →
      (∫ g, R g ^ k * degreeFactor k (R g) (X b g) t ∂μ) = ∫ g, R g ^ k * X b g ∂μ)
    (k : ℕ) (hk : 2 ≤ k) :
    (∫ g, R g ^ k ∂μ) = (∫ g, R g ^ 2 ∂μ) / ((k:ℝ)-1) := by
  have hpos : 0 < (k:ℝ)-1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [eq_div_iff hpos.ne',mul_comm]
  clear hpos
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    exact (degree_moment_step hR hX (fun g => (hr g).1) (fun g => (hr g).2) hb
      (fun g hg => hs g hg.ne') hi hk (inv k hk)).trans ih

end QuadraticTwists.Hilbert.Hecke
