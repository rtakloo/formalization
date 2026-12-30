import Manin.Products
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §4, p. 31. Continuous displacement tests for localized weights.
The two applications of (4.8) below use q g and |q| g. In particular,
the norm estimate is a second product-test limit. -/

namespace Manin

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- The limiting coefficient for the adelic and Picard tests. -/
noncomputable def testConstant (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ) : ℂ :=
  (D.beta : ℂ) * (∫ x, φ x ∂D.omega) * (∫ v, ψ v ∂D.sigma)

/-- The coefficient obtained by taking pointwise norms of both tests. -/
noncomputable def normConstant (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ) : ℝ :=
  D.beta * (∫ x, ‖φ x‖ ∂D.omega) * (∫ v, ‖ψ v‖ ∂D.sigma)

variable [SMul ℝ V]

/-- One complex atom of the localized discrete measure in (4.8). -/
noncomputable def atomWeight (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (q : ℝ → ℝ) (B : ℝ) (x : P) : ℂ :=
  φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
    ((q (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ) /
      ((Real.log B ^ (D.b - 1) : ℝ) : ℂ)

variable [TopologicalSpace A] [TopologicalSpace V]

/-- Convergence against each bounded continuous g of the absolute weights
and the complex weights. Neither limit uses a sharp interval test. -/
theorem tendsto_cutoff_weights {D : CountingData P A V} (hv : VagueProducts D)
    {φ : A → ℂ} {ψ : V → ℂ} {q : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hq : Continuous q) (hk : HasCompactSupport q) {R : ℝ}
    (hR : ∀ t, R < t → q t = 0) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun B => ∑ x ∈ D.window (B * Real.exp R),
      ‖atomWeight D φ ψ q B x‖ * g (Real.log (D.height x) - Real.log B)) atTop
      (𝓝 (∫ t, (|q t| * normConstant D φ ψ) * g t)) ∧
    Tendsto (fun B => ∑ x ∈ D.window (B * Real.exp R),
      g (Real.log (D.height x) - Real.log B) • atomWeight D φ ψ q B x) atTop
      (𝓝 (∫ t, g t • ((q t : ℂ) * testConstant D φ ψ))) := by
  constructor
  · have hcn : HasCompactSupport (fun v => (‖ψ v‖ : ℂ)) :=
      hc.comp_left (g := fun z : ℂ => (‖z‖ : ℂ)) (by simp)
    have hm := hv (fun a => (‖φ a‖ : ℂ)) (fun v => (‖ψ v‖ : ℂ))
      (Complex.continuous_ofReal.comp hφ.norm) (Complex.continuous_ofReal.comp hψ.norm)
      hcn (fun t => |q t| * g t) (hq.abs.mul g.continuous)
      (hk.abs.mul_right (f' := g)) R (fun t ht => by simp [hR t ht])
    have he : (∫ t, (|q t| * normConstant D φ ψ) * g t) =
        (∫ t, |q t| * g t) * normConstant D φ ψ := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)
    simp only [integral_complex_ofReal] at hm
    apply Filter.tendsto_ofReal_iff.mp
    rw [he, normConstant]
    simp only [Complex.ofReal_mul]
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hlog : 0 < Real.log B ^ (D.b - 1) := pow_pos (Real.log_pos hB) _
    rw [productSum, Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [atomWeight, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (D.height_pos x), abs_of_pos hlog, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · have hz := hv φ ψ hφ hψ hc (fun t => q t * g t) (hq.mul g.continuous)
      (hk.mul_right (f' := g)) R (fun t ht => by simp [hR t ht])
    have he : (∫ t, g t • ((q t : ℂ) * testConstant D φ ψ)) =
        ((∫ t, q t * g t : ℝ) : ℂ) * testConstant D φ ψ := by
      rw [← integral_complex_ofReal, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [he]
    apply hz.congr'
    filter_upwards with B
    rw [productSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [atomWeight, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
    ring

end Manin
