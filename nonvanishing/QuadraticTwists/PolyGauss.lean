import QuadraticTwists.MellinBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A polynomial against a Gaussian

The contour move of §21.1 is applied to an integrand that is not bounded
on the strip but grows at most polynomially there, so the two estimates
that the bounded case settles by a constant — integrability on a vertical
line and decay on a horizontal side — need a polynomial weighed against
`exp (-t^2)`.  Everything here follows from one explicit inequality,
`pow_le_exp`, so no compactness or supremum argument is needed and the
constants are visible.
-/
noncomputable section
namespace QuadraticTwists.PolyGauss
open Real Filter Topology MeasureTheory

/-- `x^m ≤ m^m e^x` for `x ≥ 0`: the single-term bound on the
exponential series, obtained from `1+y ≤ e^y` at `y = x/m`. -/
theorem pow_le_exp {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    x^m ≤ (m:ℝ)^m * Real.exp x := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hy : (0:ℝ) ≤ x/m := by positivity
  have h1 : x/m ≤ Real.exp (x/m) := by
    have := Real.add_one_le_exp (x/m)
    linarith
  have h2 : (x/m)^m ≤ (Real.exp (x/m))^m := pow_le_pow_left hy h1 m
  have h3 : (Real.exp (x/m))^m = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 : x^m = (m:ℝ)^m * (x/m)^m := by
    rw [div_pow, mul_div_cancel₀]
    positivity
  rw [h4, ← h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A polynomial of degree `d` is dominated by `e^(t²/2)`, with an
explicit constant. -/
theorem poly_le_gauss (d : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (1+|t|)^d ≤ A * Real.exp (t^2/2) := by
  set m : ℕ := d+1 with hmdef
  refine ⟨2^d * (1 + 2^m * (m:ℝ)^m), ?_, fun t => ?_⟩
  · have h1 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ 1 + 2^m * (m:ℝ)^m := le_add_of_nonneg_right (by positivity)
    nlinarith
  · have hexp : (1:ℝ) ≤ Real.exp (t^2/2) := Real.one_le_exp (by positivity)
    -- the pure power
    have hpow : |t|^d ≤ 2^m * (m:ℝ)^m * Real.exp (t^2/2) := by
      rcases le_or_lt |t| 1 with h | h
      · have h1 : |t|^d ≤ 1 := pow_le_one₀ (abs_nonneg t) h
        have h2 : (1:ℝ) ≤ 2^m * (m:ℝ)^m := by
          have : (1:ℝ) ≤ (m:ℝ)^m := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega))
          have h3 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
          nlinarith
        nlinarith
      · have hd : d ≤ 2*m := by omega
        have h1 : |t|^d ≤ |t|^(2*m) := pow_le_pow_right₀ h.le hd
        have h2 : |t|^(2*m) = (t^2)^m := by
          rw [pow_mul, sq_abs]
        have h3 : (t^2)^m = 2^m * ((t^2/2)^m) := by
          rw [div_pow, mul_div_cancel₀]
          positivity
        have h4 : (t^2/2)^m ≤ (m:ℝ)^m * Real.exp (t^2/2) :=
          pow_le_exp (by omega) (by positivity)
        calc |t|^d ≤ 2^m * ((t^2/2)^m) := by rw [← h3, ← h2]; exact h1
          _ ≤ 2^m * ((m:ℝ)^m * Real.exp (t^2/2)) := by gcongr
          _ = 2^m * (m:ℝ)^m * Real.exp (t^2/2) := by ring
    -- and the binomial step
    have hsplit : (1+|t|)^d ≤ 2^d * (1 + |t|^d) := by
      rcases le_or_lt |t| 1 with h | h
      · have h1 : (1+|t|)^d ≤ 2^d := pow_le_pow_left₀ (by positivity) (by linarith) d
        have h2 : (0:ℝ) ≤ |t|^d := by positivity
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
      · have h1 : (1+|t|)^d ≤ (2*|t|)^d := pow_le_pow_left₀ (by positivity) (by linarith) d
        have h2 : (2*|t|)^d = 2^d * |t|^d := by rw [mul_pow]
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
    calc (1+|t|)^d ≤ 2^d * (1 + |t|^d) := hsplit
      _ ≤ 2^d * (Real.exp (t^2/2) + 2^m * (m:ℝ)^m * Real.exp (t^2/2)) := by
          gcongr
      _ = 2^d * (1 + 2^m * (m:ℝ)^m) * Real.exp (t^2/2) := by ring

/-- A polynomial against the Gaussian weight is integrable. -/
theorem integrable_poly_damping (d : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^d * Real.exp (-(t^2))) := by
  obtain ⟨A, hA, hle⟩ := poly_le_gauss d
  have hhalf : Integrable (fun t : ℝ => Real.exp (-(1/2) * t^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  refine (hhalf.const_mul A).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (((continuous_const.add continuous_abs).pow d).mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).aestronglyMeasurable
  · have hb : (1+|t|)^d * Real.exp (-(t^2)) ≤ A * Real.exp (-(1/2) * t^2) := by
      have h1 : (1+|t|)^d * Real.exp (-(t^2))
          ≤ (A * Real.exp (t^2/2)) * Real.exp (-(t^2)) := by
        gcongr
        exact hle t
      have h2 : (A * Real.exp (t^2/2)) * Real.exp (-(t^2)) = A * Real.exp (-(1/2) * t^2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      linarith [h2 ▸ h1]
    have h0 : (0:ℝ) ≤ (1+|t|)^d * Real.exp (-(t^2)) := by positivity
    rw [Real.norm_of_nonneg h0]
    simpa using hb

/-- A polynomial against the Gaussian still vanishes on the horizontal
sides, where the modulus of the point is at least its height. -/
theorem tendsto_poly_gauss (d : ℕ) :
    Tendsto (fun T : ℝ => (1+T)^d * Real.exp (-(T^2))/T) atTop (𝓝 0) := by
  obtain ⟨A, hA, hle⟩ := poly_le_gauss d
  have hlim : Tendsto (fun T : ℝ => A * Real.exp (-(1/2) * T^2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(1/2) * T^2) atTop atBot := by
      have h2 : Tendsto (fun T : ℝ => T^2) atTop atTop := tendsto_pow_atTop (by norm_num)
      simpa using h2.const_mul_atTop_of_neg (by norm_num : (-(1/2):ℝ) < 0)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun T hT => by positivity⟩)
    (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hlim
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le one_pos hT
  have habs : |T| = T := abs_of_pos hT0
  have h1 : (1+T)^d * Real.exp (-(T^2)) ≤ A * Real.exp (-(1/2) * T^2) := by
    have h2 : (1+T)^d * Real.exp (-(T^2))
        ≤ (A * Real.exp (T^2/2)) * Real.exp (-(T^2)) := by
      gcongr
      simpa [habs] using hle T
    have h3 : (A * Real.exp (T^2/2)) * Real.exp (-(T^2)) = A * Real.exp (-(1/2) * T^2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith [h3 ▸ h2]
  calc (1+T)^d * Real.exp (-(T^2))/T ≤ (1+T)^d * Real.exp (-(T^2))/1 := by
        gcongr
      _ = (1+T)^d * Real.exp (-(T^2)) := by ring
      _ ≤ A * Real.exp (-(1/2) * T^2) := h1

end QuadraticTwists.PolyGauss
