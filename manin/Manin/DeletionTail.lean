import Manin.PlaceBoxes
import Manin.PlaceAsymptotics

/-! §3, Corollary 3.4. The mass of a late exceptional event inside a
translated bounded set tends to zero uniformly in the translation. -/

namespace Manin

open MeasureTheory Set Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal NumberField

theorem tendsto_reference_mass_of_summable {ι : Type*} {Y : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] {μ : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (μ v)]
    {L : ∀ v, Set (Y v)} (hL : Summable (fun v => ‖(μ v).real (L v) - 1‖)) :
    Tendsto (fun v => μ v (L v)) cofinite (𝓝 1) := by
  have h₀ : Tendsto (fun v => (μ v).real (L v) - 1) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hL.tendsto_cofinite_zero
  have h₁ : Tendsto (fun v => (μ v).real (L v)) cofinite (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using h₀.add_const 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.tendsto_ofReal h₁).congr' (Eventually.of_forall fun v =>
    ofReal_measureReal (measure_ne_top _ _))

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {ν : Measure X} {u : X → W}
    {Y Z : ℕ → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, MeasurableSpace (Z v)]
    {μ : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (μ v)]
    {η : ∀ v, Measure (Z v)} [∀ v, SFinite (η v)]
    {a : ∀ v, Y v → W} {b : ∀ v, Z v → W} {L Ω : ∀ v, Set (Y v)}
    (e : ∀ v, X ≃ᵐ (Y v × Z v)) (he : ∀ v, ν.map (e v) = (μ v).prod (η v))
    (hs : ∀ v y z, u ((e v).symm (y,z)) = a v y + b v z)
    (hu : Measurable u) (hb : VolumeBoxBound ν u) (hp : ∀ v, 0 < μ v (L v))

include he hs hu hb hp

/-- Countable subadditivity suffices, without independence of the exceptional events. -/
theorem uniform_deletion_tail (hL : Summable (fun v => ‖(μ v).real (L v) - 1‖))
    (ha : ∀ v, ∀ y ∈ L v, a v y = 0) {B : Set W} (hB : Bornology.IsBounded B)
    (hΩ : ∀ v, MeasurableSet (Ω v)) (hsum : Summable (fun v => (μ v).real (Ω v)))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t, ν (⋃ v ≥ N, {x | (e v x).1 ∈ Ω v ∧ u x - t ∈ B}) < ε := by
  obtain ⟨M,hM,h⟩ := uniform_place_boxes e he hs hu hb hp
    (tendsto_reference_mass_of_summable hL) ha hB
  have hfin : (∑' v, μ v (Ω v)) ≠ ⊤ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun v => measureReal_nonneg) hsum
    have heq' : (∑' v, μ v (Ω v)) = ENNReal.ofReal (∑' v, (μ v).real (Ω v)) := by
      rw [heq]
      exact tsum_congr fun v => (ofReal_measureReal (measure_ne_top _ _)).symm
    exact heq'.symm ▸ ENNReal.ofReal_ne_top
  have hm : (∑' v, μ v (Ω v) * M) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hfin hM
  have ht := ENNReal.tendsto_sum_nat_add (fun v => μ v (Ω v) * M) hm
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN t
  refine lt_of_le_of_lt ?_ hN
  let E := fun v : ℕ => {x | (e v x).1 ∈ Ω v ∧ u x - t ∈ B}
  have hsub : (⋃ v ≥ N, E v) ⊆ ⋃ k, E (k + N) := by
    refine iUnion_subset fun v => iUnion_subset fun hv => ?_
    exact subset_iUnion_of_subset (v - N) (by rw [Nat.sub_add_cancel hv])
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun k => h (k + N) _ (hΩ _) t))

/-- At good finite places the two error terms of order q⁻² are summable. -/
theorem uniform_deletion_tail_of_inv_sq {K : Type} [Field K] [NumberField K]
    {V : ℕ → HeightOneSpectrum (𝓞 K)} (hV : Function.Injective V)
    (hL : (fun v => (μ v).real (L v) - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    (ha : ∀ v, ∀ y ∈ L v, a v y = 0) {B : Set W} (hB : Bornology.IsBounded B)
    (hΩ : ∀ v, MeasurableSet (Ω v))
    (hbad : (fun v => (μ v).real (Ω v)) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t, ν (⋃ v ≥ N, {x | (e v x).1 ∈ Ω v ∧ u x - t ∈ B}) < ε := by
  have hq := summable_inv_placeNorm_sq hV
  exact uniform_deletion_tail e he hs hu hb hp (summable_of_isBigO_nat hq hL).norm
    ha hB hΩ (summable_of_isBigO_nat hq hbad) ε hε

end Manin
