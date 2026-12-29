import HilbertAbsoluteSeries
import HilbertKernelPeriods

/-! §25. Translation kills each nonidentity ratio on the upper cell.
The kernel decomposition is required only before integration. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

theorem upper_split {R U : Type} [One R] [Countable R] [MeasurableSpace U]
    {μ : Measure U} (k o : U → ℂ) (D diag : ℂ) (a : R → U → ℂ)
    (hk : Integrable k μ) (ha : ∀ i, Integrable (a i) μ)
    (hs : Summable fun i => ∫ z, ‖a i z‖ ∂μ)
    (hone : (∫ z, a 1 z ∂μ) = diag)
    (he : ∀ i, i ≠ 1 → ∃ (τ : U → U) (c : ℂ), MeasurePreserving τ μ μ ∧
      c ≠ 1 ∧ ∀ᵐ z ∂μ, a i (τ z) = c * a i z)
    (split : ∀ᵐ z ∂μ, k z / D = (∑' i, a i z) + o z) :
    (∫ z, k z ∂μ) / D = diag + ∫ z, o z ∂μ := by
  have hz (i) (h : i ≠ 1) : (∫ z, a i z ∂μ) = 0 := by
    obtain ⟨τ,c,hτ,hc,ht⟩ := he i h
    have hm := (ha i).aestronglyMeasurable
    rw [← hτ.map_eq] at hm
    have e := integral_map hτ.measurable.aemeasurable hm
    rw [hτ.map_eq,integral_congr_ae ht,integral_const_mul] at e
    exact (mul_eq_zero.mp (show (c-1)*(∫ z, a i z ∂μ) = 0 by
      rw [sub_mul,← e,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hc)
  have ho : o =ᵐ[μ] (fun z => k z / D - ∑' i, a i z) := by
    filter_upwards [split] with z h
    rw [h,add_sub_cancel_left]
  rw [integral_congr_ae ho,integral_sub (hk.div_const D) (absolute_series a ha hs),
    integral_div,← integral_tsum_of_summable_integral_norm ha hs,tsum_eq_single 1 hz,hone]
  ring

end QuadraticTwists.Hilbert.Hecke
