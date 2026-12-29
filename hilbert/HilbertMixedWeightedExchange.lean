import HilbertMixedShellExchange

/-! §23. Weight the shell sum by the integrable spectral transform.
Only the weighted shell functions need individual integrability. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset Filter

theorem mixed_weighted_exchange {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℂ) (f : Ω → ℤ → ℂ) (C : ℝ) (hA : Integrable A μ)
    (hf : ∀ k, Integrable (fun σ => A σ * f σ k) μ)
    (hs : ∀ σ, Summable fun k => ‖f σ k‖)
    (hb : ∀ σ, (∑' k, ‖f σ k‖) ≤ C) :
    (Summable fun k => ‖∫ σ, A σ * f σ k ∂μ‖) ∧
    Integrable (fun σ => A σ * ∑' k, f σ k) μ ∧
    (∑' k, ∫ σ, A σ * f σ k ∂μ) = ∫ σ, A σ * ∑' k, f σ k ∂μ := by
  let F := fun k σ => A σ * f σ k
  have h1 (σ) : Summable fun k => ‖F k σ‖ := by
    simp only [F,norm_mul]
    exact (hs σ).mul_left _
  have h2 (σ) : (∑' k, ‖F k σ‖) ≤ ‖A σ‖ * C := by
    simp only [F,norm_mul,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hb σ) (norm_nonneg _)
  have hg := hA.norm.mul_const C
  obtain ⟨ha,he⟩ := mixed_shell_exchange μ F _ hg hf h1 h2
  refine ⟨ha,hg.mono' ?_ ?_,by simpa only [F,tsum_mul_left] using he⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
      (f := fun s σ => ∑ k ∈ s, F k σ) ?_ ?_
    · intro s
      exact (integrable_finset_sum s (fun k _ => hf k)).aestronglyMeasurable
    exact Eventually.of_forall fun σ => ((hs σ).of_norm.hasSum.mul_left (A σ))
  exact Eventually.of_forall fun σ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hs σ)).trans (hb σ)) (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
