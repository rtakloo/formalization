import QuadraticTwists.MellinBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # The vertical contour shift of §5

`MellinBounds.Contour` was a premise. It is the residue theorem for
`exp(z^2) F z / (2 π z)` between the lines `Re = 2` and `Re = a`, and
Mathlib's Cauchy-Goursat theorem for a rectangle proves it: the Gaussian
factor kills the horizontal sides, and the pole at the origin is removed
by `dslope`, whose explicit remainder is an arctangent.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.MellinBounds
open Sieve Functional Real MeasureTheory Set Filter Topology

variable {a B : ℝ} {F : ℂ → ℂ}

theorem line_mem (a t : ℝ) : (line a t).re ∈ uIcc 2 a := by
  rw [line_re]; exact right_mem_uIcc

theorem line_mem_two (a t : ℝ) : (line 2 t).re ∈ uIcc 2 a := by
  rw [line_re]; exact left_mem_uIcc

theorem continuous_g_line (ha : a ≠ 0) : Continuous (fun t : ℝ => g (line a t)) := by
  unfold g
  exact Continuous.div (by unfold line; fun_prop) (by unfold line; fun_prop)
    (fun t => mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (line_ne ha t))

/-- The vertical integrand is dominated by a Gaussian on each line of
the strip, so it is integrable there. -/
theorem line_integrable_of_bounded {c : ℝ} (hc : c ≠ 0)
    (hmem : ∀ t : ℝ, (line c t).re ∈ uIcc 2 a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z)
    (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) :
    Integrable (fun t => g (line c t) * F (line c t)) := by
  have hl : Continuous (line c) := by unfold line; fun_prop
  have hF : Continuous (fun t : ℝ => F (line c t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hd _ (hmem t)).continuousAt.comp hl.continuousAt
  have hbnd : ∀ t : ℝ, ‖g (line c t) * F (line c t)‖ ≤ (cost c * B) * damping t := by
    intro t
    rw [norm_mul, mul_right_comm (cost c) B (damping t)]
    exact mul_le_mul (g_bound hc t) (hB _ (hmem t)) (norm_nonneg _)
      ((norm_nonneg _).trans (g_bound hc t))
  exact (damping_integrable.const_mul _).mono'
    ((continuous_g_line hc).mul hF).aestronglyMeasurable (Eventually.of_forall hbnd)

/-- The reciprocal of a point of the line, in real and imaginary parts. -/
theorem line_inv {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    (line c y)⁻¹ = ((c/(c^2+y^2) : ℝ) : ℂ) - Complex.I * ((y/(c^2+y^2) : ℝ) : ℂ) := by
  have hn : (0:ℝ) < c^2 + y^2 := by positivity
  have hd : ((c^2 + y^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hns : Complex.normSq (line c y) = c^2 + y^2 := by
    simp only [line, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.inv_def, hns]
  simp only [line, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp
  ring

/-- The antiderivative of the simple pole along a vertical line. -/
theorem pole_deriv {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.arctan (y/c) : ℝ) : ℂ) -
        Complex.I * ((Real.log (c^2+y^2)/2 : ℝ) : ℂ)) ((line c y)⁻¹) y := by
  have hn : (0:ℝ) < c^2 + y^2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.arctan (y/c)) (c/(c^2+y^2)) y := by
    have hq : HasDerivAt (fun y : ℝ => y/c) (1/c) y := by
      simpa [div_eq_mul_inv, one_div] using (hasDerivAt_id y).mul_const c⁻¹
    have := (Real.hasDerivAt_arctan (y/c)).comp y hq
    convert this using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun y : ℝ => Real.log (c^2+y^2)/2) (y/(c^2+y^2)) y := by
    have hb : HasDerivAt (fun y : ℝ => c^2 + y^2) (2*y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add (c^2))
    have := (hb.log hn.ne').div_const 2
    convert this using 1
    field_simp
    ring
  have := (h1.ofReal_comp.sub ((h2.ofReal_comp).const_mul Complex.I))
  rw [line_inv hc y]
  exact this

theorem pole_integral {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ y in (-T)..T, (line c y)⁻¹ = ((2 * Real.arctan (T/c) : ℝ) : ℂ) := by
  have hcont : Continuous (fun y : ℝ => (line c y)⁻¹) := by
    apply Continuous.inv₀ (by unfold line; fun_prop) (fun y => line_ne hc y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => pole_deriv hc y)
    (hcont.intervalIntegrable _ _)]
  have : ((-T)^2 : ℝ) = T^2 := by ring
  rw [this, neg_div, Real.arctan_neg]
  push_cast
  ring

/-- Cauchy-Goursat on the rectangle with corners on the two lines. -/
theorem rect_zero {f : ℂ → ℂ} {T : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → z.im ∈ uIcc (-T) T → DifferentiableAt ℂ f z) :
    ((∫ x in (2:ℝ)..a, f (x + (-T : ℝ)*Complex.I)) -
        (∫ x in (2:ℝ)..a, f (x + (T:ℝ)*Complex.I))) +
      Complex.I * (∫ y in (-T)..T, f (line a y)) -
      Complex.I * (∫ y in (-T)..T, f (line 2 y)) = 0 := by
  have hre : ((2:ℂ) + ((-T : ℝ):ℂ)*Complex.I).re = 2 := by simp
  have hre' : ((a:ℂ) + ((T:ℝ):ℂ)*Complex.I).re = a := by simp
  have him : ((2:ℂ) + ((-T : ℝ):ℂ)*Complex.I).im = -T := by simp
  have him' : ((a:ℂ) + ((T:ℝ):ℂ)*Complex.I).im = T := by simp
  have hbox : ∀ z : ℂ, z ∈ uIcc (2:ℝ) a ×ℂ uIcc (-T) T → DifferentiableAt ℂ f z := by
    intro z hz
    exact hd z (Complex.mem_reProdIm.mp hz).1 (Complex.mem_reProdIm.mp hz).2
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    ((2:ℂ) + ((-T : ℝ):ℂ)*Complex.I) ((a:ℂ) + ((T:ℝ):ℂ)*Complex.I) ∅ countable_empty
    (by
      rw [hre, hre', him, him']
      exact fun z hz => (hbox z hz).continuousAt.continuousWithinAt)
    (by
      rw [hre, hre', him, him']
      intro z hz
      refine hbox z ?_
      rw [Complex.mem_reProdIm]
      obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hz.1
      refine ⟨?_, ?_⟩
      · simpa [Set.uIcc, inf_eq_min, sup_eq_max] using Ioo_subset_Icc_self h1
      · simpa [Set.uIcc, inf_eq_min, sup_eq_max] using Ioo_subset_Icc_self h2)
  rw [hre, hre', him, him'] at key
  simpa only [line, smul_eq_mul, Complex.ofReal_neg] using key

/-- A horizontal side is bounded by its length times the bound on it. -/
theorem horizontal_le {f : ℂ → ℂ} {C u : ℝ}
    (hb : ∀ x : ℝ, x ∈ uIcc (2:ℝ) a → ‖f (x + (u:ℝ)*Complex.I)‖ ≤ C) :
    ‖∫ x in (2:ℝ)..a, f (x + (u:ℝ)*Complex.I)‖ ≤ C * |a - 2| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hb x (uIoc_subset_uIcc hx)

theorem gauss_over_linear : Tendsto (fun T : ℝ => Real.exp (-(T^2))/T) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun T hT => by positivity⟩)
    (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Real.exp (-(T^2)) ≤ Real.exp (-T) := Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-(T^2))/T ≤ Real.exp (-T)/T := by gcongr
    _ ≤ Real.exp (-T)/1 := by gcongr
    _ = Real.exp (-T) := by ring

theorem line_norm_ge {x u : ℝ} : |u| ≤ ‖(x:ℂ) + (u:ℝ)*Complex.I‖ := by
  have : ((x:ℂ) + (u:ℝ)*Complex.I).im = u := by simp
  simpa [this] using Complex.abs_im_le_norm ((x:ℂ) + (u:ℝ)*Complex.I)

theorem exp_sq_re {x u : ℝ} : (((x:ℂ) + (u:ℝ)*Complex.I)^2).re = x^2 - u^2 := by
  simp [pow_two, Complex.mul_re]

/-- The Gaussian bound on a horizontal side, where the modulus of the
point is at least the height. -/
theorem gauss_side {x u : ℝ} (hu : 0 < |u|) (hx : x ∈ uIcc (2:ℝ) a) :
    ‖g ((x:ℂ) + (u:ℝ)*Complex.I)‖ ≤
      Real.exp ((max 2 |a|)^2) / (2*π) * (Real.exp (-(|u|^2))/|u|) := by
  set z : ℂ := (x:ℂ) + (u:ℝ)*Complex.I with hz
  have hnorm : |u| ≤ ‖z‖ := line_norm_ge
  have hsub : uIcc (2:ℝ) a ⊆ Icc (-(max 2 |a|)) (max 2 |a|) := by
    refine Set.uIcc_subset_Icc ⟨by linarith [le_max_left (2:ℝ) |a|], le_max_left (2:ℝ) |a|⟩ ?_
    exact ⟨by linarith [neg_abs_le a, le_max_right (2:ℝ) |a|],
      le_trans (le_abs_self a) (le_max_right (2:ℝ) |a|)⟩
  have hxm := hsub hx
  have hxb : x^2 ≤ (max 2 |a|)^2 := sq_le_sq' hxm.1 hxm.2
  have hnum : Real.exp (x^2) * Real.exp (-(u^2)) ≤
      Real.exp ((max 2 |a|)^2) * Real.exp (-(u^2)) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hxb) (Real.exp_pos _).le
  have hden : (0:ℝ) < 2*π*|u| := by positivity
  have hle : 2*π*|u| ≤ 2*π*‖z‖ :=
    mul_le_mul_of_nonneg_left hnorm (by positivity : (0:ℝ) ≤ 2*π)
  calc ‖g z‖ = Real.exp (x^2) * Real.exp (-(u^2)) / (2*π*‖z‖) := by
        rw [g, norm_div, Complex.norm_exp, hz, exp_sq_re, norm_mul, norm_mul,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, sub_eq_add_neg,
          Real.exp_add]
    _ ≤ Real.exp ((max 2 |a|)^2) * Real.exp (-(u^2)) / (2*π*|u|) :=
        div_le_div₀ (by positivity) hnum hden hle
    _ = Real.exp ((max 2 |a|)^2) / (2*π) * (Real.exp (-(|u|^2))/|u|) := by
        rw [sq_abs]
        field_simp

/-- The vertical integrand as a function on the plane. -/
def integrand (F : ℂ → ℂ) (z : ℂ) := g z * F z

theorem integrand_diff {z : ℂ} (hz : z ≠ 0) (h : DifferentiableAt ℂ F z) :
    DifferentiableAt ℂ (integrand F) z := by
  have hne : (2:ℂ) * (Real.pi:ℂ) * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz
  have hg : DifferentiableAt ℂ g z := by
    unfold g
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hne
  exact hg.mul h

theorem integrand_side {x u : ℝ} (hu : 0 < |u|) (hx : x ∈ uIcc (2:ℝ) a)
    (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) (hBnn : 0 ≤ B) :
    ‖integrand F ((x:ℂ) + (u:ℝ)*Complex.I)‖ ≤
      (Real.exp ((max 2 |a|)^2)/(2*π) * B) * (Real.exp (-(|u|^2))/|u|) := by
  have hre : (((x:ℂ) + (u:ℝ)*Complex.I)).re = x := by simp
  rw [integrand, norm_mul]
  calc ‖g ((x:ℂ) + (u:ℝ)*Complex.I)‖ * ‖F ((x:ℂ) + (u:ℝ)*Complex.I)‖
      ≤ (Real.exp ((max 2 |a|)^2)/(2*π) * (Real.exp (-(|u|^2))/|u|)) * B :=
        mul_le_mul (gauss_side hu hx) (hB _ (by rw [hre]; exact hx)) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- Both horizontal sides vanish in the limit. -/
theorem horizontal_tendsto (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) (hBnn : 0 ≤ B)
    (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a, integrand F ((x:ℂ) + ((σ*T : ℝ):ℂ)*Complex.I))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun T : ℝ =>
      ((Real.exp ((max 2 |a|)^2)/(2*π) * B) * (Real.exp (-(T^2))/T)) * |a - 2|)
      atTop (𝓝 0) := by
    have h := (gauss_over_linear.const_mul
      (Real.exp ((max 2 |a|)^2)/(2*π) * B)).mul_const |a - 2|
    simpa using h
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hbound
  have hTpos : (0:ℝ) < T := by linarith
  have habs : |σ*T| = T := by rw [abs_mul, hσ, one_mul, abs_of_pos hTpos]
  have hu : 0 < |σ*T| := by rw [habs]; exact hTpos
  have := horizontal_le (a := a) (f := integrand F) (u := σ*T)
    (fun x hx => integrand_side hu hx hB hBnn)
  rwa [habs] at this

/-- Both lines on the same side of the origin: no pole, so the two
vertical integrals agree. -/
theorem contour_pos (hpos : 0 < a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z)
    (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) :
    verticalAt 2 F - verticalAt a F = 0 := by
  have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB _ (line_mem a 0))
  have hz0 : ∀ z : ℂ, z.re ∈ uIcc 2 a → z ≠ 0 := by
    intro z hz h
    rw [Set.mem_uIcc] at hz
    have hre : z.re = 0 := by rw [h]; simp
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hrect := fun T : ℝ => rect_zero (a := a) (f := integrand F) (T := T)
    (fun z hz _ => integrand_diff (hz0 z hz) (hd z hz))
  have hh1 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      integrand F ((x:ℂ) + ((T : ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    simpa using horizontal_tendsto (a := a) (B := B) hB hBnn 1 (by norm_num)
  have hh2 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      integrand F ((x:ℂ) + ((-T : ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    simpa using horizontal_tendsto (a := a) (B := B) hB hBnn (-1) (by norm_num)
  have hva : Tendsto (fun T : ℝ => ∫ y in (-T)..T, integrand F (line a y)) atTop
      (𝓝 (verticalAt a F)) := by
    simpa [verticalAt, integrand] using MeasureTheory.intervalIntegral_tendsto_integral
      (line_integrable_of_bounded hpos.ne' (fun t => line_mem a t) hd hB)
      tendsto_neg_atTop_atBot tendsto_id
  have hv2 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, integrand F (line 2 y)) atTop
      (𝓝 (verticalAt 2 F)) := by
    simpa [verticalAt, integrand] using MeasureTheory.intervalIntegral_tendsto_integral
      (line_integrable_of_bounded (a := a) (by norm_num) (fun t => line_mem_two a t) hd hB)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hh2.sub hh1).add (hva.const_mul Complex.I)).sub (hv2.const_mul Complex.I)
  have hzero : Tendsto (fun T : ℝ => ((∫ x in (2:ℝ)..a,
      integrand F ((x:ℂ) + ((-T : ℝ):ℂ)*Complex.I)) - (∫ x in (2:ℝ)..a,
      integrand F ((x:ℂ) + ((T : ℝ):ℂ)*Complex.I))) +
      Complex.I * (∫ y in (-T)..T, integrand F (line a y)) -
      Complex.I * (∫ y in (-T)..T, integrand F (line 2 y))) atTop (𝓝 0) := by
    simpa only [hrect] using tendsto_const_nhds
  have he := tendsto_nhds_unique hzero hlim
  have hI : Complex.I * (verticalAt 2 F - verticalAt a F) = 0 := by
    rw [mul_sub]; linear_combination he
  exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero

/-- The Gaussian times the test function: the numerator whose pole at
the origin is simple. -/
def gaussTimes (F : ℂ → ℂ) (z : ℂ) := Complex.exp (z^2) * F z

theorem gaussTimes_zero (F : ℂ → ℂ) : gaussTimes F 0 = F 0 := by
  simp [gaussTimes]

theorem gaussTimes_diff {z : ℂ} (h : DifferentiableAt ℂ F z) :
    DifferentiableAt ℂ (gaussTimes F) z := by
  unfold gaussTimes
  exact DifferentiableAt.mul (by fun_prop) h

/-- The removed pole, off the origin. -/
theorem dslope_quot {z : ℂ} (hz : z ≠ 0) :
    dslope (gaussTimes F) 0 z = (Complex.exp (z^2) * F z - F 0)/z := by
  rw [dslope_of_ne _ hz, slope_def_field, gaussTimes_zero, gaussTimes, sub_zero]

/-- Off the origin the removed pole is the integrand less an explicit
simple pole with residue `F 0`. -/
theorem dslope_eq {z : ℂ} (hz : z ≠ 0) :
    dslope (gaussTimes F) 0 z / (2*(π:ℂ)) =
      integrand F z - (F 0/(2*(π:ℂ))) * z⁻¹ := by
  rw [dslope_quot hz, integrand, g]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem arctan_limit_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => Real.arctan (T/c)) atTop (𝓝 (π/2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Filter.Tendsto.atTop_div_const hc tendsto_id)

theorem arctan_limit_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun T : ℝ => Real.arctan (T/c)) atTop (𝓝 (-(π/2))) := by
  have h : Tendsto (fun T : ℝ => T/c) atTop atBot := by
    have h1 : Tendsto (fun T : ℝ => T/(-c)) atTop atTop :=
      Filter.Tendsto.atTop_div_const (neg_pos.2 hc) tendsto_id
    refine Tendsto.congr (fun T => ?_) (tendsto_neg_atTop_atBot.comp h1)
    simp only [Function.comp_apply]
    field_simp
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h

/-- With the origin inside the strip the removed pole is differentiable
across it. -/
theorem dslope_diff (hneg : a < 0)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) {z : ℂ}
    (hz : z.re ∈ uIcc 2 a) : DifferentiableAt ℂ (dslope (gaussTimes F) 0) z := by
  rcases eq_or_ne z 0 with rfl | hne
  · set r : ℝ := min (-a) 2 with hr
    have hrpos : 0 < r := lt_min (by linarith) (by norm_num)
    have hsub : Metric.ball (0:ℂ) r ⊆ {w : ℂ | w.re ∈ uIcc 2 a} := by
      intro w hw
      have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : ‖w‖ < r := by simpa [Complex.dist_eq] using hw
      have h3 : |w.re| < r := lt_of_le_of_lt h1 h2
      rw [abs_lt] at h3
      have hra : r ≤ -a := min_le_left _ _
      have hr2 : r ≤ 2 := min_le_right _ _
      simp only [Set.mem_setOf_eq, Set.mem_uIcc]
      exact Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have hball : Metric.ball (0:ℂ) r ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hrpos
    have hdon : DifferentiableOn ℂ (gaussTimes F) (Metric.ball (0:ℂ) r) :=
      fun w hw => (gaussTimes_diff (hd w (hsub hw))).differentiableWithinAt
    exact ((Complex.differentiableOn_dslope hball).mpr hdon).differentiableAt hball
  · exact (differentiableAt_dslope_of_ne hne).mpr (gaussTimes_diff (hd z hz))

/-- The bound on a horizontal side for the removed pole: the numerator
is bounded and the modulus of the point is at least the height. -/
theorem dslope_side {x u : ℝ} (hu : 0 < |u|) (hx : x ∈ uIcc (2:ℝ) a)
    (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) :
    ‖dslope (gaussTimes F) 0 ((x:ℂ) + (u:ℝ)*Complex.I) / (2*(π:ℂ))‖ ≤
      ((Real.exp ((max 2 |a|)^2) * B + ‖F 0‖)/(2*π)) * (1/|u|) := by
  set z : ℂ := (x:ℂ) + (u:ℝ)*Complex.I with hz
  have hre : z.re = x := by simp [hz]
  have hzne : z ≠ 0 := by
    intro h
    have him : z.im = u := by simp [hz]
    rw [h] at him
    simp at him
    exact hu.ne' (by simp [← him])
  have hnorm : |u| ≤ ‖z‖ := line_norm_ge
  have hsub : uIcc (2:ℝ) a ⊆ Icc (-(max 2 |a|)) (max 2 |a|) := by
    refine Set.uIcc_subset_Icc ⟨by linarith [le_max_left (2:ℝ) |a|], le_max_left (2:ℝ) |a|⟩ ?_
    exact ⟨by linarith [neg_abs_le a, le_max_right (2:ℝ) |a|],
      le_trans (le_abs_self a) (le_max_right (2:ℝ) |a|)⟩
  have hxm := hsub hx
  have hxb : x^2 ≤ (max 2 |a|)^2 := sq_le_sq' hxm.1 hxm.2
  have hnum : ‖Complex.exp (z^2) * F z - F 0‖ ≤ Real.exp ((max 2 |a|)^2) * B + ‖F 0‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, Complex.norm_exp, hz, exp_sq_re]
    refine mul_le_mul ?_ (hB z (by rw [hre]; exact hx)) (norm_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
  have hpi : (0:ℝ) < 2*π := by positivity
  rw [dslope_quot hzne, div_div, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le]
  rw [div_le_iff₀ (by positivity)]
  have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB _ (line_mem a 0))
  have hA : 0 ≤ Real.exp ((max 2 |a|)^2) * B + ‖F 0‖ := by positivity
  have hrhs : ((Real.exp ((max 2 |a|)^2) * B + ‖F 0‖)/(2*π)) * (1/|u|) * (‖z‖*(2*π))
      = (Real.exp ((max 2 |a|)^2) * B + ‖F 0‖) * (‖z‖/|u|) := by
    field_simp [hu.ne', Real.pi_ne_zero]
    ring
  rw [hrhs]
  have hge : 1 ≤ ‖z‖/|u| := (one_le_div hu).mpr hnorm
  calc ‖Complex.exp (z^2) * F z - F 0‖
      ≤ Real.exp ((max 2 |a|)^2) * B + ‖F 0‖ := hnum
    _ = (Real.exp ((max 2 |a|)^2) * B + ‖F 0‖) * 1 := by ring
    _ ≤ (Real.exp ((max 2 |a|)^2) * B + ‖F 0‖) * (‖z‖/|u|) :=
        mul_le_mul_of_nonneg_left hge hA

/-- The integrand with the pole at the origin removed. -/
def polePart (F : ℂ → ℂ) (z : ℂ) := dslope (gaussTimes F) 0 z / (2*(π:ℂ))

theorem polePart_diff (hneg : a < 0)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) {z : ℂ}
    (hz : z.re ∈ uIcc 2 a) : DifferentiableAt ℂ (polePart F) z :=
  (dslope_diff hneg hd hz).div_const _

theorem polePart_horizontal (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B)
    (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a, polePart F ((x:ℂ) + ((σ*T : ℝ):ℂ)*Complex.I))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun T : ℝ =>
      (((Real.exp ((max 2 |a|)^2) * B + ‖F 0‖)/(2*π)) * (1/T)) * |a - 2|) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.const_mul
      ((Real.exp ((max 2 |a|)^2) * B + ‖F 0‖)/(2*π))).mul_const |a - 2|)
    simpa [one_div] using h
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hbound
  have hTpos : (0:ℝ) < T := by linarith
  have habs : |σ*T| = T := by rw [abs_mul, hσ, one_mul, abs_of_pos hTpos]
  have hu : 0 < |σ*T| := by rw [habs]; exact hTpos
  have := horizontal_le (a := a) (f := polePart F) (u := σ*T)
    (fun x hx => dslope_side hu hx hB)
  rwa [habs] at this

theorem two_arctan_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ((2 * Real.arctan (T/c) : ℝ) : ℂ)) atTop (𝓝 ((π:ℝ):ℂ)) := by
  have h : Tendsto (fun T : ℝ => (2 * Real.arctan (T/c) : ℝ)) atTop (𝓝 π) := by
    have h0 := (arctan_limit_pos hc).const_mul 2
    rw [show (2:ℝ)*(π/2) = π by ring] at h0
    exact h0
  exact (Complex.continuous_ofReal.tendsto _).comp h

theorem two_arctan_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun T : ℝ => ((2 * Real.arctan (T/c) : ℝ) : ℂ)) atTop (𝓝 ((-π:ℝ):ℂ)) := by
  have h : Tendsto (fun T : ℝ => (2 * Real.arctan (T/c) : ℝ)) atTop (𝓝 (-π)) := by
    have h0 := (arctan_limit_neg hc).const_mul 2
    rw [show (2:ℝ)*(-(π/2)) = -π by ring] at h0
    exact h0
  exact (Complex.continuous_ofReal.tendsto _).comp h

/-- On each line the removed pole is the integrand less the explicit
arctangent. -/
theorem vertical_split {c : ℝ} (hc : c ≠ 0) (T : ℝ)
    (hmem : ∀ t : ℝ, (line c t).re ∈ uIcc 2 a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) :
    (∫ y in (-T)..T, polePart F (line c y)) =
      (∫ y in (-T)..T, integrand F (line c y)) -
        (F 0/(2*(π:ℂ))) * ((2 * Real.arctan (T/c) : ℝ) : ℂ) := by
  have hl : Continuous (line c) := by unfold line; fun_prop
  have hFc : Continuous (fun t : ℝ => F (line c t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hd _ (hmem t)).continuousAt.comp hl.continuousAt
  have h1 : Continuous (fun y : ℝ => integrand F (line c y)) := by
    unfold integrand
    exact (continuous_g_line hc).mul hFc
  have h2 : Continuous (fun y : ℝ => (F 0/(2*(π:ℂ))) * (line c y)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ hl fun y => line_ne hc y)
  simp only [polePart]
  rw [intervalIntegral.integral_congr
    (g := fun y => integrand F (line c y) - (F 0/(2*(π:ℂ))) * (line c y)⁻¹)
    (fun y _ => dslope_eq (line_ne hc y))]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, pole_integral hc]

/-- The lines on opposite sides of the origin: the difference is the
residue at the simple pole. -/
theorem contour_neg (hneg : a < 0)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z)
    (hB : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) :
    verticalAt 2 F - verticalAt a F = F 0 := by
  have hpi : ((π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrect := fun T : ℝ => rect_zero (a := a) (f := polePart F) (T := T)
    (fun z hz _ => polePart_diff hneg hd hz)
  have hh1 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      polePart F ((x:ℂ) + ((T : ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    simpa using polePart_horizontal (a := a) (B := B) hB 1 (by norm_num)
  have hh2 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      polePart F ((x:ℂ) + ((-T : ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    simpa using polePart_horizontal (a := a) (B := B) hB (-1) (by norm_num)
  have hva0 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, integrand F (line a y)) atTop
      (𝓝 (verticalAt a F)) := by
    simpa [verticalAt, integrand] using MeasureTheory.intervalIntegral_tendsto_integral
      (line_integrable_of_bounded hneg.ne (fun t => line_mem a t) hd hB)
      tendsto_neg_atTop_atBot tendsto_id
  have hv20 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, integrand F (line 2 y)) atTop
      (𝓝 (verticalAt 2 F)) := by
    simpa [verticalAt, integrand] using MeasureTheory.intervalIntegral_tendsto_integral
      (line_integrable_of_bounded (a := a) (by norm_num) (fun t => line_mem_two a t) hd hB)
      tendsto_neg_atTop_atBot tendsto_id
  have hva : Tendsto (fun T : ℝ => ∫ y in (-T)..T, polePart F (line a y)) atTop
      (𝓝 (verticalAt a F + F 0/2)) := by
    have h := hva0.sub ((two_arctan_neg hneg).const_mul (F 0/(2*(π:ℂ))))
    have hre : verticalAt a F - F 0/(2*(π:ℂ)) * ((-π:ℝ):ℂ) = verticalAt a F + F 0/2 := by
      push_cast
      field_simp
      ring
    rw [hre] at h
    exact h.congr (fun T => (vertical_split hneg.ne T (fun t => line_mem a t) hd).symm)
  have hv2 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, polePart F (line 2 y)) atTop
      (𝓝 (verticalAt 2 F - F 0/2)) := by
    have h := hv20.sub ((two_arctan_pos (by norm_num : (0:ℝ) < 2)).const_mul (F 0/(2*(π:ℂ))))
    have hre : verticalAt 2 F - F 0/(2*(π:ℂ)) * ((π:ℝ):ℂ) = verticalAt 2 F - F 0/2 := by
      field_simp
      ring
    rw [hre] at h
    exact h.congr (fun T =>
      (vertical_split (a := a) (by norm_num) T (fun t => line_mem_two a t) hd).symm)
  have hlim := ((hh2.sub hh1).add (hva.const_mul Complex.I)).sub (hv2.const_mul Complex.I)
  have hzero : Tendsto (fun T : ℝ => ((∫ x in (2:ℝ)..a,
      polePart F ((x:ℂ) + ((-T : ℝ):ℂ)*Complex.I)) - (∫ x in (2:ℝ)..a,
      polePart F ((x:ℂ) + ((T : ℝ):ℂ)*Complex.I))) +
      Complex.I * (∫ y in (-T)..T, polePart F (line a y)) -
      Complex.I * (∫ y in (-T)..T, polePart F (line 2 y))) atTop (𝓝 0) := by
    simpa only [hrect] using tendsto_const_nhds
  have he := tendsto_nhds_unique hzero hlim
  have hI : Complex.I * (verticalAt 2 F - verticalAt a F - F 0) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)

/-- **The contour shift of §5.** -/
theorem contour_holds : Contour := by
  intro a F ha hd hB
  obtain ⟨B, hB⟩ := hB
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [if_pos hneg]
    exact contour_neg hneg hd hB
  · rw [if_neg (by linarith)]
    exact contour_pos hpos hd hB

theorem inputs_hold : Inputs := ⟨contour_holds⟩

end QuadraticTwists.Arithmetic.MellinBounds
