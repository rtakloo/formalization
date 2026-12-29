import HilbertAbsoluteSeries

/-! §25. L¹ convergence of periodized sums. The proof uses the
lintegral argument of Mathlib's DominatedConvergence.integral_tsum. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped ENNReal

theorem absolute_series_ae {U I : Type} [MeasurableSpace U] [Countable I] {μ : Measure U}
    (f : I → U → ℂ) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ z, ‖f i z‖ ∂μ) :
    ∀ᵐ z ∂μ, Summable fun i => f i z := by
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
  exact ha.mono fun _ h => h.of_norm

variable {G A B : Type} [AddGroup G] [MeasurableSpace G] [Countable G]
  [AddAction G A] [MeasurableSpace A] [MeasurableVAdd G A]
  {μ : Measure A} [VAddInvariantMeasure G A μ] {s : Set A} [Countable B]

theorem unfold_summable_ae (h : IsAddFundamentalDomain G s μ) (f : B → A → ℂ)
    (hf : ∀ b, Integrable (f b) μ) (hs : Summable fun b => ∫ x, ‖f b x‖ ∂μ) :
    ∀ᵐ x ∂μ.restrict s, Summable fun p : B × G => f p.1 (p.2 +ᵥ x) := by
  let u := fun p : B × G => fun x => f p.1 (p.2 +ᵥ x)
  have hi (p : B × G) : Integrable (u p) (μ.restrict s) :=
    (((measurePreserving_vadd p.2 μ).integrable_comp
      (hf p.1).aestronglyMeasurable).mpr (hf p.1)).integrableOn
  have ha : Summable (fun p => ∫ x in s, ‖u p x‖ ∂μ) := by
    refine (summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mpr ⟨?_,?_⟩
    · intro b
      have ht : Summable (fun g : G => (∫⁻ x in s, ‖f b (g +ᵥ x)‖ₑ ∂μ).toReal) :=
        ENNReal.summable_toReal (by
          rw [← h.lintegral_eq_tsum'' (fun x => ‖f b x‖ₑ)]
          exact (hf b).hasFiniteIntegral.ne)
      exact ht.congr (fun g => (integral_norm_eq_lintegral_enorm
        (hi (b,g)).aestronglyMeasurable).symm)
    · exact hs.congr fun b => h.integral_eq_tsum'' _ (hf b).norm
  exact absolute_series_ae u hi ha

theorem measurable_summable {Z I : Type} [MeasurableSpace Z] [Countable I]
    (f : I → Z → ℂ) (hm : ∀ i, Measurable (f i)) :
    MeasurableSet {x | Summable fun i => f i x} := by
  have he : {x | Summable fun i => f i x} = {x | (∑' i, ‖f i x‖ₑ) ≠ ∞} := by
    ext x
    change Summable (fun i => f i x) ↔ _
    rw [← summable_norm_iff]
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.symm
  rw [he]
  exact ((Measurable.ennreal_tsum (fun i => (hm i).enorm))
    (measurableSet_singleton ∞)).compl

end QuadraticTwists.Hilbert.Hecke
