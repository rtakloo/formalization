import Manin.Period
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Proposition 8.4. Unfold a smoothed periodization using absolute
integrability under left translation. No common finite window is needed. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {Γ : Subgroup G} [Countable Γ] {f : G → ℝ} {F : G → ℂ}

theorem torus_unfold_of_finite (dg : Measure G) [dg.IsMulLeftInvariant]
    (hf : Measurable f) (hF : Measurable F)
    (hfin : (∫⁻ x, ∑' γ : Γ, ‖(f ((γ : G)⁻¹ * x) : ℂ) * F x‖ₑ ∂dg) < ⊤) :
    (∫ x, (periodize Γ f x : ℂ) * F x ∂dg) =
      ∫ k, ∑' γ : Γ, (f k : ℂ) * F ((γ : G) * k) ∂dg := by
  let q (γ : Γ) (x : G) := (f ((γ : G)⁻¹ * x) : ℂ) * F x
  let p (γ : Γ) (k : G) := (f k : ℂ) * F ((γ : G) * k)
  have hq (γ : Γ) : AEStronglyMeasurable (q γ) dg :=
    ((hf.comp (measurable_id.const_mul (γ : G)⁻¹)).complex_ofReal.mul hF).aestronglyMeasurable
  have hp (γ : Γ) : AEStronglyMeasurable (p γ) dg :=
    (hf.complex_ofReal.mul (hF.comp (measurable_id.const_mul (γ : G)))).aestronglyMeasurable
  have hv (γ : Γ) (k : G) : q γ ((γ : G) * k) = p γ k := by simp [p, q]
  have hqfin : (∑' γ : Γ, ∫⁻ x, ‖q γ x‖ₑ ∂dg) < ⊤ := by
    rw [← lintegral_tsum (fun γ => (hq γ).enorm)]
    exact hfin
  have hpfin : (∑' γ : Γ, ∫⁻ k, ‖p γ k‖ₑ ∂dg) < ⊤ := by
    refine lt_of_eq_of_lt (tsum_congr fun γ => ?_) hqfin
    rw [← lintegral_mul_left_eq_self (μ := dg) (fun x => ‖q γ x‖ₑ) (γ : G)]
    simp only [hv]
  have he (x : G) : (periodize Γ f x : ℂ) * F x = ∑' γ : Γ, q γ x := by
    simp only [q, tsum_mul_right, ← Complex.ofReal_tsum, periodize_inv_tsum]
  simp_rw [he]
  rw [integral_tsum hq hqfin.ne, integral_tsum hp hpfin.ne]
  refine tsum_congr fun γ => ?_
  rw [← integral_mul_left_eq_self (μ := dg) (q γ) (γ : G)]
  simp only [hv]

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology Γ]

omit [MeasurableSpace G] [MeasurableMul G] [Countable Γ] in
theorem torus_periodize_enorm (hΓ : IsClosed (Γ : Set G)) (hk : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (x : G) (z : ℂ) :
    (∑' γ : Γ, ‖(f ((γ : G)⁻¹ * x) : ℂ) * z‖ₑ) = ‖(periodize Γ f x : ℂ) * z‖ₑ := by
  have hs : Summable fun γ : Γ => f ((γ : G) * x) :=
    summable_of_finite_support (finite_periodize_support hΓ hk x)
  have hi : Summable fun γ : Γ => f ((γ : G)⁻¹ * x) := ((Equiv.inv Γ).summable_iff (f := fun γ : Γ => f ((γ : G) * x))).mpr hs
  have hc (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg hr]
  simp only [enorm_mul, hc _ (hn _), hc _ (periodize_nonneg Γ hn x), ENNReal.tsum_mul_right]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ : Γ => hn ((γ : G)⁻¹ * x)) hi, periodize_inv_tsum]

theorem torus_unfold [OpensMeasurableSpace G] (dg : Measure G) [dg.IsMulLeftInvariant]
    (hΓ : IsClosed (Γ : Set G)) (hf : Continuous f) (hk : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hF : Measurable F)
    (hi : Integrable (fun x => (periodize Γ f x : ℂ) * F x) dg) :
    (∫ x, (periodize Γ f x : ℂ) * F x ∂dg) =
      ∫ k, ∑' γ : Γ, (f k : ℂ) * F ((γ : G) * k) ∂dg := by
  apply torus_unfold_of_finite dg hf.measurable hF
  simp_rw [torus_periodize_enorm hΓ hk hn]
  exact hi.2

end Manin
