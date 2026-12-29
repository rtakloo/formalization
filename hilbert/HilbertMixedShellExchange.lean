import HilbertMixedWeylMass

/-! §23. Exchange shell summation and spectral integration using
one integrable upper bound for the sum of the absolute values. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset

theorem mixed_shell_exchange {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℤ → Ω → ℂ) (g : Ω → ℝ) (hg : Integrable g μ)
    (hf : ∀ k, Integrable (F k) μ) (hs : ∀ σ, Summable fun k => ‖F k σ‖)
    (hb : ∀ σ, (∑' k, ‖F k σ‖) ≤ g σ) :
    (Summable fun k => ‖∫ σ, F k σ ∂μ‖) ∧
    (∑' k, ∫ σ, F k σ ∂μ) = ∫ σ, ∑' k, F k σ ∂μ := by
  have h (s : Finset ℤ) : (∑ k ∈ s, ∫ σ, ‖F k σ‖ ∂μ) ≤ ∫ σ, g σ ∂μ := by
    have hi (k : ℤ) (_ : k ∈ s) := (hf k).norm
    rw [← integral_finset_sum s hi]
    exact integral_mono (integrable_finset_sum s hi) hg fun σ =>
      ((hs σ).sum_le_tsum s (fun _ _ => norm_nonneg _)).trans (hb σ)
  have ha : Summable fun k => ∫ σ, ‖F k σ‖ ∂μ :=
    summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _) h
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _) ha,
    integral_tsum_of_summable_integral_norm hf ha⟩

end QuadraticTwists.Hilbert.Hecke
