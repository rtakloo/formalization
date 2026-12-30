import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §4, pp. 29–30. Remove smoothing at the identity using one fixed
probability measure for each prescribed tolerance, uniform in translates. -/

namespace Manin

open Filter Topology MeasureTheory

/-- On the compact set carrying the measure only a fixed finite family can
contribute to the sum. Neither countability of P nor global convergence
outside this set is required. -/
theorem integrable_tsum_of_compact_window {K P : Type*} [TopologicalSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {L : Set K} {s : Finset P} {f : K → P → ℂ} (hL : IsCompact L)
    (hs : ∀ᵐ k ∂μ, k ∈ L) (hf : ∀ x, Continuous (fun k => f k x))
    (hz : ∀ k ∈ L, ∀ x ∉ s, f k x = 0) :
    Integrable (fun k => ∑' x, f k x) μ := by
  have hc : Continuous (fun k => ∑ x ∈ s, f k x) :=
    continuous_finset_sum _ fun x _ => hf x
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun k => ∑ x ∈ s, f k x) μ :=
    (integrable_const C).mono' hc.aestronglyMeasurable (hs.mono hC)
  exact hi.congr (hs.mono fun k hk => (tsum_eq_sum (hz k hk)).symm)

variable {K ι : Type*} [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
  {l : Filter ι} {S : ι → K → ℂ} {z : ℂ}

/-- Every neighborhood supplies an average converging to the same limit.
The threshold for convergence may depend on the chosen average. -/
theorem tendsto_of_small_averages
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ i, ‖S i k - S i 1‖ ≤ ε)
    (ha : ∀ U ∈ 𝓝 (1 : K), ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      (∀ᵐ k ∂μ, k ∈ U) ∧ (∀ i, Integrable (S i) μ) ∧
      Tendsto (fun i => ∫ k, S i k ∂μ) l (𝓝 z)) :
    Tendsto (fun i => S i 1) l (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf := half_pos hε
  let U := {k : K | ∀ i, ‖S i k - S i 1‖ ≤ ε / 2}
  obtain ⟨μ, hμ, hs, hi, hlim⟩ := ha U (hu _ hhalf)
  letI : IsProbabilityMeasure μ := hμ
  filter_upwards [Metric.tendsto_nhds.mp hlim _ hhalf] with i hdist
  have hb : ∀ᵐ k ∂μ, ‖S i k - S i 1‖ ≤ ε / 2 := hs.mono fun _ hk => hk i
  have hnear : dist (S i 1) (∫ k, S i k ∂μ) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    have h := norm_integral_le_of_norm_le_const (f := fun k => S i k - S i 1) hb
    rw [integral_sub (hi i) (integrable_const _)] at h
    simpa using h
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hnear hdist).trans_eq
    (add_halves ε))

/-- Apply the small-average argument with the comparison error (4.7)
and the independent limit (4.5) of the adelic mean. -/
theorem tendsto_of_small_averages_sub {mean : ι → ℂ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ i, ‖S i k - S i 1‖ ≤ ε)
    (hm : Tendsto mean l (𝓝 z))
    (ha : ∀ U ∈ 𝓝 (1 : K), ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      (∀ᵐ k ∂μ, k ∈ U) ∧ (∀ i, Integrable (S i) μ) ∧
      Tendsto (fun i => (∫ k, S i k ∂μ) - mean i) l (𝓝 0)) :
    Tendsto (fun i => S i 1) l (𝓝 z) := by
  apply tendsto_of_small_averages hu
  intro U hU
  obtain ⟨μ, hp, hs, hi, hlim⟩ := ha U hU
  refine ⟨μ, hp, hs, hi, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hlim.add hm

end Manin
