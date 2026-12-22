import QuadraticTwists.RankDiagonalShift
import QuadraticTwists.TaylorCoeff
import QuadraticTwists.ContourShift
import QuadraticTwists.PolyGauss

/-! # §21.1: the shift with a pole of order `j+1`

`DiffTrace.GaussianShift` is the contour shift for
`e^(s²) P(s²) F(s)/s^(j+1)`.  The numerator is split by
[`Taylor.peel`](TaylorCoeff.lean) into its expansion to order `j` and a
remainder divisible by `s^(j+1)`; the remainder integrates to the same
thing on both lines, and of the explicit terms only the simple pole
survives.  This file first identifies the coefficient of `s^j` in the
numerator with the sum on the right of the statement.
-/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Arithmetic Arithmetic.MellinBounds Arithmetic.Functional Finset MeasureTheory Set Filter
  Topology Real
open QuadraticTwists.Taylor

/-- The entire factor of the numerator, as a function of `s²`. -/
def base (p : ℕ → ℂ) (j : ℕ) : ℂ → ℂ :=
  fun w => (∑ h ∈ range (j/2+1), p h * w^h) * Complex.exp w

/-- The numerator of the integrand: `P(s²) e^(s²) F(s)`. -/
def num (p : ℕ → ℂ) (j : ℕ) (F : ℂ → ℂ) : ℂ → ℂ :=
  fun s => base p j (s^2) * F s

theorem differentiable_base (p : ℕ → ℂ) (j : ℕ) : Differentiable ℂ (base p j) := by
  unfold base
  apply Differentiable.mul _ Complex.differentiable_exp
  exact Differentiable.sum fun h _ => (differentiable_const _).mul ((differentiable_id).pow h)

/-- The coefficients of the entire factor are the ones the statement
names. -/
theorem coeff_base (p : ℕ → ℂ) (j : ℕ) {n : ℕ} (hn : n ≤ j/2) :
    coeff (base p j) n = gaussianCoeff p n := by
  have hpoly : Differentiable ℂ (fun w : ℂ => ∑ h ∈ range (j/2+1), p h * w^h) :=
    Differentiable.sum fun h _ => (differentiable_const _).mul ((differentiable_id).pow h)
  have h := coeff_mul' (r := 1) one_pos hpoly.differentiableOn
    Complex.differentiable_exp.differentiableOn n
  rw [show base p j = fun w : ℂ => (∑ h ∈ range (j/2+1), p h * w^h) * Complex.exp w from rfl, h]
  rw [gaussianCoeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < j/2+1 := by have := mem_range.1 hi; omega
  rw [coeff_poly p (j/2+1) hi', coeff_exp]
  congr 1
  unfold ec
  push_cast
  simp

/-- **The coefficient of `s^j` in the numerator.** -/
theorem coeff_num (p : ℕ → ℂ) (j : ℕ) {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    coeff (num p j F) j
      = ∑ n ∈ range (j/2+1), gaussianCoeff p n *
          (iteratedDeriv (j-2*n) F 0 / ((j-2*n).factorial : ℂ)) := by
  unfold num
  have hr1 : (0:ℝ) < min r 1 := lt_min hr one_pos
  have hsub : Metric.ball (0:ℂ) (min r 1) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsq : Differentiable ℂ (fun s : ℂ => s^2) := differentiable_id.pow 2
  have hA : DifferentiableOn ℂ (fun s : ℂ => base p j (s^2)) (Metric.ball 0 (min r 1)) :=
    fun z _ => (((differentiable_base p j).comp hsq) z).differentiableWithinAt
  have hFb : DifferentiableOn ℂ F (Metric.ball 0 (min r 1)) := hF.mono hsub
  -- the Cauchy product
  have hmul := coeff_mul' hr1 hA hFb j
  -- only the even indices carry a coefficient
  have heven : ∀ k, coeff (fun s : ℂ => base p j (s^2)) k
      = if 2 ∣ k then coeff (base p j) (k/2) else 0 :=
    fun k => coeff_comp_sq (differentiable_base p j) k
  -- pad the range so that the even indices can be read off
  have hpad : ∑ k ∈ range (j+1), coeff (fun s : ℂ => base p j (s^2)) k * coeff F (j-k)
      = ∑ k ∈ range (2*(j/2+1)), coeff (fun s : ℂ => base p j (s^2)) k * coeff F (j-k) := by
    refine Finset.sum_subset (Finset.range_subset.2 (by omega)) fun k hk hk' => ?_
    have h1 : k < 2*(j/2+1) := mem_range.1 hk
    have h2 : j+1 ≤ k := by simpa using hk'
    have : ¬ (2 ∣ k) := by omega
    rw [heven k, if_neg this, zero_mul]
  rw [hmul, hpad]
  rw [Finset.sum_congr rfl (fun k _ => by rw [heven k] :
    ∀ k ∈ range (2*(j/2+1)), coeff (fun s : ℂ => base p j (s^2)) k * coeff F (j-k)
      = (if 2 ∣ k then coeff (base p j) (k/2) else 0) * coeff F (j-k))]
  rw [sum_even_weight (coeff (base p j)) (fun k => coeff F (j-k)) (j/2+1)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ j/2 := by have := mem_range.1 hn; omega
  rw [coeff_base p j hn', coeff_eq_deriv hr (j-2*n) F hF]

section

variable {c : ℝ}

theorem line_hasDeriv (c : ℝ) (y : ℝ) : HasDerivAt (line c) Complex.I y := by
  have h : HasDerivAt (fun t : ℝ => ((t:ℂ) * Complex.I)) ((1:ℂ) * Complex.I) y :=
    ((hasDerivAt_id y).ofReal_comp).mul_const Complex.I
  rw [one_mul] at h
  exact h.const_add (c:ℂ)

theorem line_zpow_deriv (hc : c ≠ 0) (n : ℤ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (line c t)^n)
      (Complex.I * ((n:ℂ) * (line c y)^(n-1))) y := by
  have h := (hasDerivAt_zpow n (line c y) (Or.inl (line_ne hc y))).scomp y (line_hasDeriv c y)
  simpa [smul_eq_mul] using h

/-- A pole of order at least two integrates in closed form. -/
theorem zpow_integral (hc : c ≠ 0) {m : ℕ} (hm : 2 ≤ m) (T : ℝ) :
    (∫ y in (-T)..T, (line c y)^(-(m:ℤ)))
      = ((line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ)))/(Complex.I*(1-(m:ℂ))) := by
  have hne : (Complex.I*(1-(m:ℂ))) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 fun h => ?_)
    have h1 : (m:ℂ) = 1 := h.symm
    have h2 : (m:ℕ) = 1 := by exact_mod_cast h1
    omega
  have hder : ∀ y ∈ uIcc (-T) T,
      HasDerivAt (fun t : ℝ => (line c t)^(1-(m:ℤ))/(Complex.I*(1-(m:ℂ))))
        ((line c y)^(-(m:ℤ))) y := by
    intro y _
    have he : (1:ℤ)-(m:ℤ)-1 = -(m:ℤ) := by ring
    have h := (line_zpow_deriv hc (1-(m:ℤ)) y).div_const (Complex.I*(1-(m:ℂ)))
    rw [he] at h
    have hI : (Complex.I) ≠ 0 := Complex.I_ne_zero
    have hm1 : ((1:ℂ)-(m:ℂ)) ≠ 0 := sub_ne_zero.2 (fun hh => by
      have h2 : (m:ℕ) = 1 := by exact_mod_cast hh.symm
      omega)
    have hlz : (line c y)^m ≠ 0 := pow_ne_zero _ (line_ne hc y)
    convert h using 1
    push_cast
    field_simp
  have hcont : IntervalIntegrable (fun y : ℝ => (line c y)^(-(m:ℤ))) volume (-T) T := by
    apply Continuous.intervalIntegrable
    have hl : Continuous (line c) := by unfold line; fun_prop
    exact hl.zpow₀ _ (fun y => Or.inl (line_ne hc y))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont, div_sub_div_same]

theorem zpow_tendsto (hc : c ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, (line c y)^(-(m:ℤ))) atTop (𝓝 0) := by
  have hmR : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hbound : Tendsto (fun T : ℝ => 2/T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2:ℝ)
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hbound
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le one_pos hT
  have hden : ‖(Complex.I*(1-(m:ℂ)))‖ = (m:ℝ)-1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have h1 : ((1:ℂ)-(m:ℂ)) = ((1-(m:ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  -- each endpoint contributes at most `1/T`
  have hb : ∀ u : ℝ, |u| = T → ‖(line c u)^(1-(m:ℤ))‖ ≤ 1/T := by
    intro u hu
    have hge : T ≤ ‖line c u‖ := by
      have h := line_norm_ge (x := c) (u := u)
      rw [hu] at h
      exact h
    have h1 : (1:ℝ) ≤ ‖line c u‖ := le_trans hT hge
    have hpow : (1:ℤ)-(m:ℤ) = -((m-1 : ℕ) : ℤ) := by omega
    rw [norm_zpow, hpow, zpow_neg, zpow_natCast, one_div]
    have hle : T ≤ ‖line c u‖^(m-1) := by
      calc T ≤ ‖line c u‖ := hge
        _ = ‖line c u‖^1 := (pow_one _).symm
        _ ≤ ‖line c u‖^(m-1) := pow_le_pow_right₀ h1 (by omega)
    gcongr
  rw [zpow_integral hc hm T, norm_div, hden]
  have hnum : ‖(line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ))‖ ≤ 2/T := by
    calc ‖(line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ))‖
        ≤ ‖(line c T)^(1-(m:ℤ))‖ + ‖(line c (-T))^(1-(m:ℤ))‖ := norm_sub_le _ _
      _ ≤ 1/T + 1/T := add_le_add (hb T (abs_of_pos hT0)) (hb (-T) (by rw [abs_neg, abs_of_pos hT0]))
      _ = 2/T := by ring
  calc ‖(line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ))‖/((m:ℝ)-1)
      ≤ ‖(line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ))‖/1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) one_pos (by linarith)
    _ = ‖(line c T)^(1-(m:ℤ)) - (line c (-T))^(1-(m:ℤ))‖ := div_one _
    _ ≤ 2/T := hnum

end

section

variable {a B : ℝ} {p : ℕ → ℂ} {j : ℕ} {F : ℂ → ℂ}

/-- The integrand of `gaussianLine` is the numerator over the pole. -/
theorem integrand_eq (p : ℕ → ℂ) (j : ℕ) (F : ℂ → ℂ) {s : ℂ} (hs : s ≠ 0) :
    evenKernel j p s * (g s * F s) = num p j F s / (2*(π:ℂ) * s^(j+1)) := by
  unfold evenKernel num base g
  have hsum : (∑ h ∈ range (j/2+1), p h * (s^2)^h)
      = ∑ h ∈ range (j/2+1), p h * s^(2*h) := by
    exact Finset.sum_congr rfl fun h _ => by rw [← pow_mul]
  rw [hsum]
  have hj : s^(j+1) ≠ 0 := pow_ne_zero _ hs
  have hjj : s^j ≠ 0 := pow_ne_zero _ hs
  field_simp
  ring

theorem pow_div_pow {s : ℂ} (hs : s ≠ 0) (k m : ℕ) :
    s^k/s^(k+m) = s^(-(m:ℤ)) := by
  rw [pow_add, zpow_neg, zpow_natCast]
  field_simp

/-- The expansion of the integrand: explicit poles and a remainder. -/
theorem integrand_split (p : ℕ → ℂ) (j : ℕ) (F : ℂ → ℂ) {s : ℂ} (hs : s ≠ 0) :
    num p j F s / (2*(π:ℂ) * s^(j+1))
      = (∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
            * s^(-((j+1-k : ℕ)):ℤ))
        + Taylor.rem (num p j F) (j+1) s/(2*(π:ℂ)) := by
  have hpi : (2*(π:ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.ofReal_ne_zero]
  have hj : s^(j+1) ≠ 0 := pow_ne_zero _ hs
  have hpeel := Taylor.peel (num p j F) (j+1) s
  have hterm : ∀ k ∈ range (j+1),
      (Taylor.coeff (num p j F) k/(2*(π:ℂ))) * s^(-((j+1-k : ℕ)):ℤ)
        = (Taylor.coeff (num p j F) k * s^k)/(2*(π:ℂ) * s^(j+1)) := by
    intro k hk
    have hk' : k ≤ j := by have := mem_range.1 hk; omega
    have hsplit : j+1 = k + (j+1-k) := by omega
    rw [← pow_div_pow hs k (j+1-k), ← hsplit]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hpeel]
  field_simp
  ring

/-- On a vertical line off the origin the even kernel is bounded. -/
theorem evenKernel_bound {c : ℝ} (hc : c ≠ 0) (p : ℕ → ℂ) (j : ℕ) (t : ℝ) :
    ‖evenKernel j p (line c t)‖ ≤ ∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h) := by
  have hcl : |c| ≤ ‖line c t‖ := by
    simpa [line_re] using Complex.abs_re_le_norm (line c t)
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hnpos : 0 < ‖line c t‖ := lt_of_lt_of_le hcpos hcl
  rw [evenKernel, norm_div, norm_pow]
  rw [div_le_iff₀ (by positivity)]
  calc ‖∑ h ∈ range (j/2+1), p h * (line c t)^(2*h)‖
      ≤ ∑ h ∈ range (j/2+1), ‖p h * (line c t)^(2*h)‖ := norm_sum_le _ _
    _ = ∑ h ∈ range (j/2+1), ‖p h‖ * ‖line c t‖^(2*h) := by
        exact Finset.sum_congr rfl fun h _ => by rw [norm_mul, norm_pow]
    _ ≤ ∑ h ∈ range (j/2+1), (‖p h‖/|c|^(j-2*h)) * ‖line c t‖^j := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hh' : 2*h ≤ j := by have := mem_range.1 hh; omega
        have hsplit : j = 2*h + (j-2*h) := by omega
        have hc' : |c|^(j-2*h) ≤ ‖line c t‖^(j-2*h) :=
          pow_le_pow_left₀ hcpos.le hcl _
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc ‖p h‖ * ‖line c t‖^(2*h) * |c|^(j-2*h)
            ≤ ‖p h‖ * ‖line c t‖^(2*h) * ‖line c t‖^(j-2*h) := by
              gcongr
          _ = ‖p h‖ * ‖line c t‖^j := by rw [mul_assoc, ← pow_add, ← hsplit]
    _ = (∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h)) * ‖line c t‖^j := by
        rw [Finset.sum_mul]

/-- Integrability on a line, from a bound on the line alone. -/
theorem line_integrable_of_line_bound {c : ℝ} (hc : c ≠ 0) {G : ℂ → ℂ} {K : ℝ}
    (hcont : Continuous (fun t : ℝ => G (line c t)))
    (hK : ∀ t : ℝ, ‖G (line c t)‖ ≤ K) :
    Integrable (fun t : ℝ => g (line c t) * G (line c t)) := by
  have hbnd : ∀ t : ℝ, ‖g (line c t) * G (line c t)‖ ≤ (cost c * K) * damping t := by
    intro t
    rw [norm_mul, mul_right_comm (cost c) K (damping t)]
    exact mul_le_mul (g_bound hc t) (hK t) (norm_nonneg _)
      ((norm_nonneg _).trans (g_bound hc t))
  exact (damping_integrable.const_mul _).mono'
    ((continuous_g_line hc).mul hcont).aestronglyMeasurable (Eventually.of_forall hbnd)

/-- Integrability on a line, from a polynomial bound on the line: this
is the only place in the shift where the growth of the test function
across the strip enters the vertical integral. -/
theorem line_integrable_of_poly_bound {c : ℝ} (hc : c ≠ 0) {G : ℂ → ℂ} {K : ℝ} {d : ℕ}
    (hcont : Continuous (fun t : ℝ => G (line c t)))
    (hK : ∀ t : ℝ, ‖G (line c t)‖ ≤ K * (1+|t|)^d) :
    Integrable (fun t : ℝ => g (line c t) * G (line c t)) := by
  have hKnn : 0 ≤ K := by simpa using (norm_nonneg (G (line c 0))).trans (hK 0)
  have hcost : (0:ℝ) ≤ cost c := by unfold cost; positivity
  have hint : Integrable (fun t : ℝ => (1+|t|)^d * damping t) := by
    simpa [damping] using PolyGauss.integrable_poly_damping d
  refine (hint.const_mul (cost c * K)).mono'
    ((continuous_g_line hc).mul hcont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  calc ‖g (line c t)‖ * ‖G (line c t)‖
      ≤ (cost c * damping t) * (K * (1+|t|)^d) :=
        mul_le_mul (g_bound hc t) (hK t) (norm_nonneg _)
          (mul_nonneg hcost (by unfold damping; positivity))
    _ = (cost c * K) * ((1+|t|)^d * damping t) := by ring

/-- The general bound on the even kernel. -/
theorem evenKernel_norm (p : ℕ → ℂ) (j : ℕ) {s : ℂ} (hs : s ≠ 0) :
    ‖evenKernel j p s‖ ≤ (∑ h ∈ range (j/2+1), ‖p h‖ * ‖s‖^(2*h))/‖s‖^j := by
  rw [evenKernel, norm_div, norm_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ‖∑ h ∈ range (j/2+1), p h * s^(2*h)‖
      ≤ ∑ h ∈ range (j/2+1), ‖p h * s^(2*h)‖ := norm_sum_le _ _
    _ = ∑ h ∈ range (j/2+1), ‖p h‖ * ‖s‖^(2*h) := by
        exact Finset.sum_congr rfl fun h _ => by rw [norm_mul, norm_pow]

/-- Away from the unit disc the even kernel is bounded by the sum of the
moduli of its coefficients: the numerator never outgrows `s^j`. -/
theorem evenKernel_big (p : ℕ → ℂ) (j : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖evenKernel j p s‖ ≤ ∑ h ∈ range (j/2+1), ‖p h‖ := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  refine (evenKernel_norm p j hs0).trans ?_
  rw [div_le_iff₀ (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  have hh' : 2*h ≤ j := by have := mem_range.1 hh; omega
  have hle : ‖s‖^(2*h) ≤ ‖s‖^j := pow_le_pow_right₀ hs hh'
  gcongr

end

section

variable {a B : ℝ} {p : ℕ → ℂ} {j : ℕ} {F : ℂ → ℂ}

/-- A point of the strip has real part at most `max 2 |a|`. -/
theorem abs_le_max {x : ℝ} (hx : x ∈ uIcc (2:ℝ) a) : |x| ≤ max 2 |a| := by
  have hsub : uIcc (2:ℝ) a ⊆ Icc (-(max 2 |a|)) (max 2 |a|) := by
    refine Set.uIcc_subset_Icc ⟨by linarith [le_max_left (2:ℝ) |a|], le_max_left (2:ℝ) |a|⟩ ?_
    exact ⟨by linarith [neg_abs_le a, le_max_right (2:ℝ) |a|],
      le_trans (le_abs_self a) (le_max_right (2:ℝ) |a|)⟩
  exact abs_le.2 ⟨(hsub hx).1, (hsub hx).2⟩

/-- Polynomial growth across the strip, read at a point in terms of its
height alone: the real part is bounded there, so the modulus is at most
`(1+max 2 |a|)(1+|Im z|)`. -/
theorem F_poly_pt {C : ℝ} {d : ℕ}
    (hG : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ C*(1+‖z‖^d)) (hC : 0 ≤ C)
    {z : ℂ} (hz : z.re ∈ uIcc 2 a) :
    ‖F z‖ ≤ (C*(1+(1+max 2 |a|)^d)) * (1+|z.im|)^d := by
  have hM : |z.re| ≤ max 2 |a| := abs_le_max hz
  have hM0 : (0:ℝ) ≤ max 2 |a| := le_trans (abs_nonneg _) hM
  have him : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hnorm : ‖z‖ ≤ (1+max 2 |a|)*(1+|z.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    nlinarith
  have h1 : ‖z‖^d ≤ ((1+max 2 |a|)*(1+|z.im|))^d :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm d
  have h2 : (1:ℝ) ≤ (1+|z.im|)^d := one_le_pow₀ (by linarith)
  have h3 : (0:ℝ) ≤ (1+max 2 |a|)^d := by positivity
  calc ‖F z‖ ≤ C*(1+‖z‖^d) := hG z hz
    _ ≤ C*(1+((1+max 2 |a|)*(1+|z.im|))^d) := by gcongr
    _ = C*(1+(1+max 2 |a|)^d*(1+|z.im|)^d) := by rw [mul_pow]
    _ ≤ (C*(1+(1+max 2 |a|)^d)) * (1+|z.im|)^d := by nlinarith

/-- The bound on the integrand along a horizontal side. -/
theorem integrand_horizontal {x u : ℝ} (hx : x ∈ uIcc (2:ℝ) a) (hu : 1 ≤ |u|)
    (hB : ‖F ((x:ℂ)+(u:ℝ)*Complex.I)‖ ≤ B) :
    ‖evenKernel j p ((x:ℂ)+(u:ℝ)*Complex.I) *
        (g ((x:ℂ)+(u:ℝ)*Complex.I) * F ((x:ℂ)+(u:ℝ)*Complex.I))‖
      ≤ ((∑ h ∈ range (j/2+1), ‖p h‖) *
          (Real.exp ((max 2 |a|)^2)/(2*π)) * B) * (Real.exp (-(|u|^2))/|u|) := by
  set s : ℂ := (x:ℂ)+(u:ℝ)*Complex.I with hsdef
  have hre : s.re = x := by simp [hsdef]
  have hnorm : |u| ≤ ‖s‖ := line_norm_ge
  have hs1 : 1 ≤ ‖s‖ := le_trans hu hnorm
  have hk := evenKernel_big p j hs1
  have hg := gauss_side (a := a) (lt_of_lt_of_le one_pos hu) hx
  have hF : ‖F s‖ ≤ B := hB
  have hBnn : 0 ≤ B := (norm_nonneg _).trans hF
  have hsum : 0 ≤ ∑ h ∈ range (j/2+1), ‖p h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [norm_mul, norm_mul]
  have h1 : ‖g s‖ * ‖F s‖
      ≤ (Real.exp ((max 2 |a|)^2)/(2*π) * (Real.exp (-(|u|^2))/|u|)) * B :=
    mul_le_mul hg hF (norm_nonneg _) (by positivity)
  calc ‖evenKernel j p s‖ * (‖g s‖ * ‖F s‖)
      ≤ (∑ h ∈ range (j/2+1), ‖p h‖) *
          ((Real.exp ((max 2 |a|)^2)/(2*π) * (Real.exp (-(|u|^2))/|u|)) * B) :=
        mul_le_mul hk h1 (by positivity) hsum
    _ = ((∑ h ∈ range (j/2+1), ‖p h‖) * (Real.exp ((max 2 |a|)^2)/(2*π)) * B) *
          (Real.exp (-(|u|^2))/|u|) := by ring

/-- The bound on the remainder along a horizontal side: the integrand
decays, and each explicit pole is at most `1/|u|`. -/
theorem rem_horizontal_le {x u : ℝ} (hx : x ∈ uIcc (2:ℝ) a) (hu : 1 ≤ |u|)
    (hB : ‖F ((x:ℂ)+(u:ℝ)*Complex.I)‖ ≤ B) :
    ‖Taylor.rem (num p j F) (j+1) ((x:ℂ)+(u:ℝ)*Complex.I)/(2*(π:ℂ))‖
      ≤ ((∑ h ∈ range (j/2+1), ‖p h‖) *
          (Real.exp ((max 2 |a|)^2)/(2*π)) * B) * (Real.exp (-(|u|^2))/|u|)
        + (∑ k ∈ range (j+1), ‖Taylor.coeff (num p j F) k‖/(2*π)) * (1/|u|) := by
  set s : ℂ := (x:ℂ)+(u:ℝ)*Complex.I with hsdef
  have hnorm : |u| ≤ ‖s‖ := line_norm_ge
  have hs1 : 1 ≤ ‖s‖ := le_trans hu hnorm
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs1
    simp at hs1
    linarith
  have hupos : 0 < |u| := lt_of_lt_of_le one_pos hu
  have hpi : (0:ℝ) < 2*π := by positivity
  -- the remainder is the integrand less the explicit poles
  have hsplit := integrand_split p j F hs0
  have hint := integrand_eq p j F hs0
  have hrem : Taylor.rem (num p j F) (j+1) s/(2*(π:ℂ))
      = evenKernel j p s * (g s * F s)
        - ∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
            * s^(-((j+1-k : ℕ)):ℤ) := by
    rw [hint, hsplit]
    ring
  rw [hrem]
  refine (norm_sub_le _ _).trans (add_le_add (integrand_horizontal hx hu hB) ?_)
  calc ‖∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
          * s^(-((j+1-k : ℕ)):ℤ)‖
      ≤ ∑ k ∈ range (j+1), ‖(Taylor.coeff (num p j F) k/(2*(π:ℂ)))
          * s^(-((j+1-k : ℕ)):ℤ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (j+1), (‖Taylor.coeff (num p j F) k‖/(2*π)) * (1/|u|) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hm : 1 ≤ (j+1-k : ℕ) := by have := mem_range.1 hk; omega
        have hz : ‖s^(-((j+1-k : ℕ)):ℤ)‖ ≤ 1/|u| := by
          rw [norm_zpow, zpow_neg, zpow_natCast, one_div]
          have hle : |u| ≤ ‖s‖^(j+1-k) := by
            calc |u| ≤ ‖s‖ := hnorm
              _ = ‖s‖^1 := (pow_one _).symm
              _ ≤ ‖s‖^(j+1-k) := pow_le_pow_right₀ hs1 hm
          gcongr
        have hc : ‖Taylor.coeff (num p j F) k/(2*(π:ℂ))‖
            = ‖Taylor.coeff (num p j F) k‖/(2*π) := by
          rw [norm_div, norm_mul, Complex.norm_ofNat,
            Complex.norm_of_nonneg Real.pi_pos.le]
        rw [norm_mul, hc]
        exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (∑ k ∈ range (j+1), ‖Taylor.coeff (num p j F) k‖/(2*π)) * (1/|u|) := by
        rw [Finset.sum_mul]

end


section

variable {a B : ℝ} {p : ℕ → ℂ} {j : ℕ} {F : ℂ → ℂ}

theorem num_diff (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) {z : ℂ}
    (hz : z.re ∈ uIcc 2 a) : DifferentiableAt ℂ (num p j F) z :=
  (((differentiable_base p j).comp (differentiable_id.pow 2)) z).mul (hd z hz)

theorem rem_diff_ne {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : DifferentiableAt ℂ f z) :
    ∀ k : ℕ, DifferentiableAt ℂ (Taylor.rem f k) z := by
  intro k
  induction k with
  | zero => simpa [Taylor.rem] using hf
  | succ k ih => rw [Taylor.rem_succ]; exact (differentiableAt_dslope_of_ne hz).2 ih

/-- The remainder is differentiable on the whole strip: away from the
origin because the numerator is, at the origin because `dslope` removes
the singularity. -/
theorem rem_num_diff (ha : a ≠ 0)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) {z : ℂ}
    (hz : z.re ∈ uIcc 2 a) : DifferentiableAt ℂ (Taylor.rem (num p j F) (j+1)) z := by
  rcases eq_or_ne z 0 with rfl | hne
  · have h0 : (0:ℝ) ∈ uIcc 2 a := by simpa using hz
    have hneg : a < 0 := by
      rw [Set.mem_uIcc] at h0
      rcases h0 with ⟨h1,_⟩ | ⟨h1,_⟩
      · linarith
      · exact lt_of_le_of_ne h1 ha
    set r : ℝ := min (-a) 2 with hr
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
    have hdon : DifferentiableOn ℂ (num p j F) (Metric.ball (0:ℂ) r) :=
      fun w hw => (num_diff hd (hsub hw)).differentiableWithinAt
    exact (Taylor.rem_diffOn hrpos hdon (j+1)).differentiableAt
      (Metric.ball_mem_nhds _ hrpos)
  · exact rem_diff_ne hne (num_diff hd hz) (j+1)

/-- The horizontal sides of the rectangle contribute nothing, even when
the test function grows polynomially across the strip. -/
theorem rem_horizontal_tendsto {C : ℝ} {d : ℕ}
    (hG : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ C*(1+‖z‖^d)) (hC : 0 ≤ C)
    (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
        Taylor.rem (num p j F) (j+1) ((x:ℂ)+((σ*T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ)))
      atTop (𝓝 0) := by
  set Cd : ℝ := C*(1+(1+max 2 |a|)^d) with hCd
  set C₁ : ℝ := (∑ h ∈ range (j/2+1), ‖p h‖) *
    (Real.exp ((max 2 |a|)^2)/(2*π)) * Cd with hC₁
  set C₂ : ℝ := ∑ k ∈ range (j+1), ‖Taylor.coeff (num p j F) k‖/(2*π) with hC₂
  have hlim : Tendsto (fun T : ℝ =>
      (C₁ * ((1+T)^d * (Real.exp (-(T^2))/T)) + C₂ * (1/T)) * |a - 2|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => C₁ * ((1+T)^d * (Real.exp (-(T^2))/T)))
        atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (PolyGauss.tendsto_poly_gauss d).const_mul C₁
    have h2 : Tendsto (fun T : ℝ => C₂ * (1/T)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.const_mul C₂
    simpa using (h1.add h2).mul_const |a - 2|
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hlim
  have hTpos : (0:ℝ) < T := lt_of_lt_of_le one_pos hT
  have habs : |σ*T| = T := by rw [abs_mul, hσ, one_mul, abs_of_pos hTpos]
  have hu : (1:ℝ) ≤ |σ*T| := by rw [habs]; exact hT
  have hb : ∀ x : ℝ, x ∈ uIcc (2:ℝ) a →
      ‖Taylor.rem (num p j F) (j+1) ((x:ℂ)+((σ*T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ))‖
        ≤ C₁ * ((1+T)^d * (Real.exp (-(T^2))/T)) + C₂ * (1/T) := by
    intro x hx
    have hre : (((x:ℂ)+((σ*T : ℝ):ℂ)*Complex.I)).re ∈ uIcc 2 a := by simpa using hx
    have him : (((x:ℂ)+((σ*T : ℝ):ℂ)*Complex.I)).im = σ*T := by simp
    have hpt : ‖F ((x:ℂ)+((σ*T : ℝ):ℂ)*Complex.I)‖ ≤ Cd * (1+T)^d := by
      have h := F_poly_pt hG hC hre
      rw [him, habs] at h
      exact h
    have h := rem_horizontal_le (a := a) (B := Cd * (1+T)^d) (p := p) (j := j) (F := F)
      hx hu hpt
    rw [habs] at h
    refine h.trans (le_of_eq ?_)
    rw [hC₁]
    ring
  exact horizontal_le (a := a)
    (f := fun w => Taylor.rem (num p j F) (j+1) w/(2*(π:ℂ))) (u := σ*T) hb

end

section

variable {a B : ℝ} {p : ℕ → ℂ} {j : ℕ} {F : ℂ → ℂ} {c : ℝ}

theorem continuous_evenKernel_line (hc : c ≠ 0) (p : ℕ → ℂ) (j : ℕ) :
    Continuous (fun t : ℝ => evenKernel j p (line c t)) := by
  have hl : Continuous (line c) := by unfold line; fun_prop
  unfold evenKernel
  refine Continuous.div ?_ (hl.pow j) (fun t => pow_ne_zero _ (line_ne hc t))
  exact continuous_finset_sum _ fun h _ => continuous_const.mul (hl.pow (2*h))

theorem continuous_F_line (hc : c ≠ 0) (hmem : ∀ t : ℝ, (line c t).re ∈ uIcc 2 a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) :
    Continuous (fun t : ℝ => F (line c t)) := by
  have hl : Continuous (line c) := by unfold line; fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (hd _ (hmem t)).continuousAt.comp hl.continuousAt

set_option maxHeartbeats 1000000 in
/-- The integrand of `gaussianLine` is integrable on each line of the
strip: the even kernel is bounded there and the Gaussian outweighs the
growth of the test function. -/
theorem integrand_integrable {C : ℝ} {d : ℕ} (hc : c ≠ 0)
    (hmem : ∀ t : ℝ, (line c t).re ∈ uIcc 2 a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z)
    (hG : ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ C*(1+‖z‖^d)) (hC : 0 ≤ C) :
    Integrable (fun t : ℝ => evenKernel j p (line c t) * (g (line c t) * F (line c t))) := by
  have hek := continuous_evenKernel_line hc p j
  have hF := continuous_F_line hc hmem hd
  set Cd : ℝ := C*(1+(1+max 2 |a|)^d) with hCd
  have hKnn : 0 ≤ ∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hK : ∀ t : ℝ, ‖evenKernel j p (line c t) * F (line c t)‖
      ≤ ((∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h)) * Cd) * (1+|t|)^d := by
    intro t
    have hpt : ‖F (line c t)‖ ≤ Cd * (1+|t|)^d := by
      have h := F_poly_pt hG hC (hmem t)
      simpa [line] using h
    rw [norm_mul]
    calc ‖evenKernel j p (line c t)‖ * ‖F (line c t)‖
        ≤ (∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h)) * (Cd * (1+|t|)^d) :=
          mul_le_mul (evenKernel_bound hc p j t) hpt (norm_nonneg _) hKnn
      _ = ((∑ h ∈ range (j/2+1), ‖p h‖/|c|^(j-2*h)) * Cd) * (1+|t|)^d := by ring
  refine (line_integrable_of_poly_bound (G := fun z => evenKernel j p z * F z) hc
    (hek.mul hF) hK).congr ?_
  filter_upwards with t
  ring

set_option maxHeartbeats 1000000 in
/-- The truncated integral, split into the explicit poles and the
remainder. -/
theorem truncated_split (ha : a ≠ 0) (hc : c ≠ 0)
    (hmem : ∀ t : ℝ, (line c t).re ∈ uIcc 2 a)
    (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) (T : ℝ) :
    (∫ y in (-T)..T, evenKernel j p (line c y) * (g (line c y) * F (line c y)))
      = (∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
            * ∫ y in (-T)..T, (line c y)^(-((j+1-k : ℕ)):ℤ))
        + ∫ y in (-T)..T, Taylor.rem (num p j F) (j+1) (line c y)/(2*(π:ℂ)) := by
  have hl : Continuous (line c) := by unfold line; fun_prop
  have hrem : Continuous (fun y : ℝ =>
      Taylor.rem (num p j F) (j+1) (line c y)/(2*(π:ℂ))) := by
    refine Continuous.div_const ?_ _
    exact continuous_iff_continuousAt.mpr fun t =>
      (rem_num_diff ha hd (hmem t)).continuousAt.comp hl.continuousAt
  have hzp : ∀ k : ℕ, Continuous (fun y : ℝ =>
      (Taylor.coeff (num p j F) k/(2*(π:ℂ))) * (line c y)^(-((j+1-k : ℕ)):ℤ)) := by
    intro k
    exact continuous_const.mul (hl.zpow₀ _ (fun y => Or.inl (line_ne hc y)))
  have hsum : Continuous (fun y : ℝ => ∑ k ∈ range (j+1),
      (Taylor.coeff (num p j F) k/(2*(π:ℂ))) * (line c y)^(-((j+1-k : ℕ)):ℤ)) :=
    continuous_finset_sum _ fun k _ => hzp k
  have hpt : ∀ y : ℝ, evenKernel j p (line c y) * (g (line c y) * F (line c y))
      = (∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
          * (line c y)^(-((j+1-k : ℕ)):ℤ))
        + Taylor.rem (num p j F) (j+1) (line c y)/(2*(π:ℂ)) := by
    intro y
    rw [integrand_eq p j F (line_ne hc y), integrand_split p j F (line_ne hc y)]
  rw [intervalIntegral.integral_congr (g := fun y =>
      (∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
        * (line c y)^(-((j+1-k : ℕ)):ℤ))
      + Taylor.rem (num p j F) (j+1) (line c y)/(2*(π:ℂ))) (fun y _ => hpt y)]
  rw [intervalIntegral.integral_add (hsum.intervalIntegrable _ _)
    (hrem.intervalIntegrable _ _)]
  congr 1
  rw [intervalIntegral.integral_finset_sum (fun k _ => (hzp k).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

/-- The limit of the explicit pole of order `j+1-k` on the line `Re = c`. -/
theorem pole_limit (hc : c ≠ 0) {k : ℕ} (hk : k < j+1) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, (line c y)^(-((j+1-k : ℕ)):ℤ)) atTop
      (𝓝 (if k = j then (if 0 < c then ((π:ℝ):ℂ) else ((-π:ℝ):ℂ)) else 0)) := by
  rcases eq_or_ne k j with hkj | hne
  · rw [if_pos hkj]
    have hm : (j+1-k : ℕ) = 1 := by omega
    have hpt : ∀ T : ℝ, (∫ y in (-T)..T, (line c y)^(-((j+1-k : ℕ)):ℤ))
        = ((2 * Real.arctan (T/c) : ℝ) : ℂ) := by
      intro T
      rw [hm]
      simp only [Nat.cast_one, zpow_neg, zpow_one]
      exact pole_integral hc T
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [if_neg (by linarith : ¬ 0 < c)]
      exact (two_arctan_neg hneg).congr (fun T => (hpt T).symm)
    · rw [if_pos hpos]
      exact (two_arctan_pos hpos).congr (fun T => (hpt T).symm)
  · rw [if_neg hne]
    have hm : 2 ≤ (j+1-k : ℕ) := by omega
    exact zpow_tendsto hc hm

end

set_option maxHeartbeats 1000000 in
/-- **The contour shift of §21.1 with a pole of order `j+1`,** for a test
function of polynomial growth across the strip. -/
theorem polyshift_holds : PolyShift := by
  intro a F j p ha hd hGex
  obtain ⟨C, d, hC, hG⟩ := hGex
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  have hmem2 : ∀ t : ℝ, (line 2 t).re ∈ uIcc 2 a := fun t => line_mem_two a t
  have hmema : ∀ t : ℝ, (line a t).re ∈ uIcc 2 a := fun t => line_mem a t
  have hpi : (2*(π:ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, Complex.ofReal_ne_zero]
  set cj : ℂ := Taylor.coeff (num p j F) j with hcj
  -- the limits of the truncated integrals
  have hSc : ∀ c : ℝ, c ≠ 0 → (∀ t : ℝ, (line c t).re ∈ uIcc 2 a) →
      Tendsto (fun T : ℝ => ∫ y in (-T)..T,
        evenKernel j p (line c y) * (g (line c y) * F (line c y))) atTop
        (𝓝 (gaussianLine j p c F)) := by
    intro c hc hmem
    simpa [gaussianLine] using MeasureTheory.intervalIntegral_tendsto_integral
      (integrand_integrable (C := C) (d := d) hc hmem hd hG hC) tendsto_neg_atTop_atBot tendsto_id
  -- the limits of the explicit poles
  have hsingle : ∀ w : ℂ, (∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
      * (if k = j then w else 0)) = (cj/(2*(π:ℂ))) * w := by
    intro w
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro hmem; exact absurd (mem_range.2 (Nat.lt_succ_self j)) hmem
  have hP : ∀ c : ℝ, c ≠ 0 →
      Tendsto (fun T : ℝ => ∑ k ∈ range (j+1), (Taylor.coeff (num p j F) k/(2*(π:ℂ)))
        * ∫ y in (-T)..T, (line c y)^(-((j+1-k : ℕ)):ℤ)) atTop
        (𝓝 ((cj/(2*(π:ℂ))) * (if 0 < c then ((π:ℝ):ℂ) else ((-π:ℝ):ℂ)))) := by
    intro c hc
    rw [← hsingle]
    exact tendsto_finset_sum _ fun k hk => (pole_limit hc (mem_range.1 hk)).const_mul _
  -- hence the remainder converges on each line
  have hR : ∀ c : ℝ, c ≠ 0 → (∀ t : ℝ, (line c t).re ∈ uIcc 2 a) →
      Tendsto (fun T : ℝ => ∫ y in (-T)..T,
        Taylor.rem (num p j F) (j+1) (line c y)/(2*(π:ℂ))) atTop
        (𝓝 (gaussianLine j p c F
          - (cj/(2*(π:ℂ))) * (if 0 < c then ((π:ℝ):ℂ) else ((-π:ℝ):ℂ)))) := by
    intro c hc hmem
    refine ((hSc c hc hmem).sub (hP c hc)).congr fun T => ?_
    rw [truncated_split ha hc hmem hd T]
    ring
  -- the rectangle, with the horizontal sides vanishing
  have hrect := fun T : ℝ => rect_zero (a := a)
    (f := fun w => Taylor.rem (num p j F) (j+1) w/(2*(π:ℂ))) (T := T)
    (fun z hz _ => (rem_num_diff ha hd hz).div_const _)
  have hh1 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      Taylor.rem (num p j F) (j+1) ((x:ℂ)+((T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ)))
      atTop (𝓝 0) := by
    simpa using rem_horizontal_tendsto (a := a) (C := C) (d := d) hG hC 1 (by norm_num)
  have hh2 : Tendsto (fun T : ℝ => ∫ x in (2:ℝ)..a,
      Taylor.rem (num p j F) (j+1) ((x:ℂ)+((-T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ)))
      atTop (𝓝 0) := by
    simpa using rem_horizontal_tendsto (a := a) (C := C) (d := d) hG hC (-1) (by norm_num)
  have hzero : Tendsto (fun T : ℝ => ((∫ x in (2:ℝ)..a,
      Taylor.rem (num p j F) (j+1) ((x:ℂ)+((-T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ))) -
      (∫ x in (2:ℝ)..a,
      Taylor.rem (num p j F) (j+1) ((x:ℂ)+((T : ℝ):ℂ)*Complex.I)/(2*(π:ℂ)))) +
      Complex.I * (∫ y in (-T)..T,
        Taylor.rem (num p j F) (j+1) (line a y)/(2*(π:ℂ))) -
      Complex.I * (∫ y in (-T)..T,
        Taylor.rem (num p j F) (j+1) (line 2 y)/(2*(π:ℂ)))) atTop (𝓝 0) := by
    simpa only [hrect] using tendsto_const_nhds
  have hlim := ((hh2.sub hh1).add ((hR a ha hmema).const_mul Complex.I)).sub
    ((hR 2 h2 hmem2).const_mul Complex.I)
  have he := tendsto_nhds_unique hzero hlim
  rw [if_pos (by norm_num : (0:ℝ) < 2)] at he
  push_cast at he
  have hpiC : ((π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (cj/(2*(π:ℂ))) * (π:ℂ) * 2 = cj := by
    have h : cj * (2*(π:ℂ)) / (2*(π:ℂ)) = cj := mul_div_cancel_right₀ cj hpi
    calc (cj/(2*(π:ℂ))) * (π:ℂ) * 2 = cj * (2*(π:ℂ)) / (2*(π:ℂ)) := by ring
      _ = cj := h
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [if_neg (by linarith : ¬ (0:ℝ) < a)] at he
    push_cast at he
    have hXY : (gaussianLine j p a F - (cj/(2*(π:ℂ))) * (-(π:ℂ)))
        = (gaussianLine j p 2 F - (cj/(2*(π:ℂ))) * (π:ℂ)) := by
      have hI : Complex.I * ((gaussianLine j p a F - (cj/(2*(π:ℂ))) * (-(π:ℂ)))
          - (gaussianLine j p 2 F - (cj/(2*(π:ℂ))) * (π:ℂ))) = 0 := by
        linear_combination -he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
    rw [if_pos hneg]
    have hr : (0:ℝ) < min (-a) 2 := lt_min (by linarith) (by norm_num)
    have hsub : Metric.ball (0:ℂ) (min (-a) 2) ⊆ {w : ℂ | w.re ∈ uIcc 2 a} := by
      intro w hw
      have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have hlt : ‖w‖ < min (-a) 2 := by simpa [Complex.dist_eq] using hw
      have h3 : |w.re| < min (-a) 2 := lt_of_le_of_lt h1 hlt
      rw [abs_lt] at h3
      have hra : min (-a) 2 ≤ -a := min_le_left _ _
      have hr2 : min (-a) 2 ≤ 2 := min_le_right _ _
      simp only [Set.mem_setOf_eq, Set.mem_uIcc]
      exact Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have hcoeff : cj = ∑ n ∈ range (j/2+1), gaussianCoeff p n *
        (iteratedDeriv (j-2*n) F 0 / ((j-2*n).factorial : ℂ)) := by
      rw [hcj]
      exact coeff_num p j hr (fun w hw => (hd w (hsub hw)).differentiableWithinAt)
    rw [← hcoeff]
    calc gaussianLine j p 2 F - gaussianLine j p a F
        = (cj/(2*(π:ℂ))) * (π:ℂ) * 2 := by linear_combination -hXY
      _ = cj := hval
  · rw [if_pos hpos] at he
    push_cast at he
    have hXY : (gaussianLine j p a F - (cj/(2*(π:ℂ))) * (π:ℂ))
        = (gaussianLine j p 2 F - (cj/(2*(π:ℂ))) * (π:ℂ)) := by
      have hI : Complex.I * ((gaussianLine j p a F - (cj/(2*(π:ℂ))) * (π:ℂ))
          - (gaussianLine j p 2 F - (cj/(2*(π:ℂ))) * (π:ℂ))) = 0 := by
        linear_combination -he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
    rw [if_neg (by linarith : ¬ a < 0)]
    linear_combination -hXY

/-- **The bounded case**, which the polynomial one contains. -/
theorem shift_holds : GaussianShift := shift_of_poly polyshift_holds

end QuadraticTwists.DiffTrace
