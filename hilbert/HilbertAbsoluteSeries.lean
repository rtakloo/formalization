import HilbertGlobalUnfold

/-! §25. L¹ convergence of periodized sums. The proof uses the
lintegral argument of Mathlib's DominatedConvergence.integral_tsum. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped ENNReal

theorem absolute_series {U I : Type} [MeasurableSpace U] [Countable I] {μ : Measure U}
    (f : I → U → ℂ) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ z, ‖f i z‖ ∂μ) :
    Integrable (fun z => ∑' i, f i z) μ := by
  have hm (i) : AEMeasurable (fun z => ‖f i z‖ₑ) μ :=
    (hi i).aestronglyMeasurable.enorm
  have ht : (∫⁻ z, ∑' i, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i) : (∫⁻ z, ‖f i z‖ₑ ∂μ) = ‖∫ z, ‖f i z‖ ∂μ‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hi i),← ofReal_norm_eq_enorm,
        Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  have ha : ∀ᵐ z ∂μ, Summable fun i => ‖f i z‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with z hz
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hz.ne
  constructor
  · apply aestronglyMeasurable_of_tendsto_ae (f := fun s : Finset I => fun z => ∑ i ∈ s, f i z)
      atTop (fun s => (integrable_finset_sum s fun i _ => hi i).aestronglyMeasurable)
    exact ha.mono fun z hz => hz.of_norm.hasSum
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr ht)
    filter_upwards [ha] with z hz
    simp only [← ofReal_norm_eq_enorm,← ENNReal.ofReal_tsum_of_nonneg
      (fun i => norm_nonneg (f i z)) hz]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hz)

end QuadraticTwists.Hilbert.Hecke
