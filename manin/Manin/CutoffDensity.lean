import Manin.ProductWeights

/-! Bounds for the limiting densities used in the localization of (4.8).
The cutoff supplies compact support even after multiplying by a continuous
displacement test. Domination uses only the sign of β and integral norms. -/

namespace Manin

open MeasureTheory
open scoped BoundedContinuousFunction

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- Integrability and domination for the three positive components.
The adelic and height tests enter only through constants. -/
theorem cutoffDensity_bounds {D : CountingData P A V} (hβ : 0 ≤ D.beta)
    (φ : A → ℂ) (ψ : V → ℂ) {q : ℝ → ℝ} (hq : Continuous q) (hk : HasCompactSupport q) :
    Integrable (fun t => |q t| * normConstant D φ ψ) ∧
    Integrable (fun t => (q t : ℂ) * testConstant D φ ψ) ∧
    (∀ t, ‖(q t : ℂ) * testConstant D φ ψ‖ ≤ |q t| * normConstant D φ ψ) ∧
    (∀ g : ℝ →ᵇ ℝ, Integrable (fun t => (|q t| * normConstant D φ ψ) * g t) ∧
      Integrable (fun t => g t • ((q t : ℂ) * testConstant D φ ψ))) := by
  have hm : Continuous (fun t => |q t| * normConstant D φ ψ) :=
    hq.abs.mul continuous_const
  have hw : Continuous (fun t => (q t : ℂ) * testConstant D φ ψ) :=
    (Complex.continuous_ofReal.comp hq).mul continuous_const
  have hmc : HasCompactSupport (fun t => |q t| * normConstant D φ ψ) :=
    hk.comp_left (g := fun r : ℝ => |r| * normConstant D φ ψ) (by simp)
  have hwc : HasCompactSupport (fun t => (q t : ℂ) * testConstant D φ ψ) :=
    hk.comp_left (g := fun r : ℝ => (r : ℂ) * testConstant D φ ψ) (by simp)
  refine ⟨hm.integrable_of_hasCompactSupport hmc, hw.integrable_of_hasCompactSupport hwc, ?_, ?_⟩
  · intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold testConstant normConstant
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have hφ := norm_integral_le_integral_norm (μ := D.omega) φ
    have hψ := norm_integral_le_integral_norm (μ := D.sigma) ψ
    exact mul_le_mul (mul_le_mul_of_nonneg_left hφ hβ) hψ (norm_nonneg _)
      (mul_nonneg hβ ((norm_nonneg _).trans hφ))
  · intro g
    exact ⟨(hm.mul g.continuous).integrable_of_hasCompactSupport (hmc.mul_right (f' := g)),
      (g.continuous.smul hw).integrable_of_hasCompactSupport (hwc.smul_left (f := g))⟩

end Manin
