import Manin.Removal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Corollary 8.5. Evaluation on the trivial unipotent group and the
real-valued height tests of (4.1) preserve the filter of translates. -/

namespace Manin

open Filter Topology MeasureTheory

variable {Γ A V : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [MeasurableSpace V]
    {D : CountingData Γ A V} {dt : Measure V} {l : Filter V}

theorem translatedAlong_of_toric
    (h : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∑' γ : Γ, ∫ _u : Unit, (((D.height γ)⁻¹ : ℝ) : ℂ) *
        (φ (D.adelic γ) * ψ (D.multiheight γ - t)) ∂Measure.dirac ()) l
          (𝓝 ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * ∫ v, ψ v ∂dt))) :
    TranslatedAlong D dt l id := by
  intro φ g hφ hg hk
  have hψ : Continuous (fun v => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hψk : HasCompactSupport (fun v => (g v : ℂ)) :=
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have ht := h φ _ hφ hψ hψk
  rw [integral_complex_ofReal] at ht
  refine ht.congr' (Eventually.of_forall fun t => tsum_congr fun γ => ?_)
  simp only [integral_dirac, id_eq, translatedWeight, div_eq_mul_inv, Complex.ofReal_mul]
  rw [mul_comm (((D.height γ)⁻¹ : ℝ) : ℂ), mul_assoc]

end Manin
