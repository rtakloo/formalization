import HilbertOrbits
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §§24–25. Unfold a free orbit against an invariant character. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal
variable {G A : Type*} [AddGroup G] [MeasurableSpace G] [Countable G]
  [AddAction G A] [MeasurableSpace A] [MeasurableVAdd G A]
  {μ : Measure A} [VAddInvariantMeasure G A μ] {s : Set A}

theorem unfold_free (h : IsAddFundamentalDomain G s μ) {f : A → ℂ} (hf : Integrable f μ) :
    (∫ x in s, ∑' g : G, f (g +ᵥ x) ∂μ) = ∫ x, f x ∂μ := by
  have hi (g : G) : Integrable (fun x => f (g +ᵥ x)) (μ.restrict s) :=
    (((measurePreserving_vadd g μ).integrable_comp hf.aestronglyMeasurable).mpr hf).integrableOn
  have hs : Summable (fun g : G => (∫⁻ x in s, ‖f (g +ᵥ x)‖ₑ ∂μ).toReal) :=
    ENNReal.summable_toReal (by
      rw [← h.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
      exact hf.hasFiniteIntegral.ne)
  have ha : Summable (fun g : G => ∫ x in s, ‖f (g +ᵥ x)‖ ∂μ) :=
    hs.congr (fun g => (integral_norm_eq_lintegral_enorm (hi g).aestronglyMeasurable).symm)
  exact (integral_tsum_of_summable_integral_norm hi ha).symm.trans (h.integral_eq_tsum'' f hf).symm

theorem unfold_twist (h : IsAddFundamentalDomain G s μ) (χ f : A → ℂ)
    (hc : ∀ (g : G) x, χ (g +ᵥ x) = χ x) (hf : Integrable (fun x => χ x * f x) μ) :
    (∫ x in s, χ x * ∑' g : G, f (g +ᵥ x) ∂μ) = ∫ x, χ x * f x ∂μ := by
  rw [← unfold_free h hf]
  simp only [hc,tsum_mul_left]

end QuadraticTwists.Hilbert.Hecke
