import Manin.VolumeBound
import Mathlib.MeasureTheory.Measure.Prod

/-! §3, Corollary 3.4. Insert a set of positive local mass to bound the
product with one place omitted. Integrating with the shifted center gives
the bound for an arbitrary measurable restriction at that place. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {Y Z W : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [NormedAddCommGroup W]
    {μ : Measure Y} {η : Measure Z} [SFinite η]
    {a : Y → W} {b : Z → W} {u : Y × Z → W} {L : Set Y} {r R : ℝ} {c M C : ℝ≥0∞}

/-- A lower bound c for the inserted mass costs a factor 1/c.
The radius does not increase at places with a = 0 on the inserted set. -/
theorem deleted_ball_bound (hs : ∀ y z, u (y,z) = a y + b z)
    (hc : 0 < c) (hL : c ≤ μ L) (ha : ∀ y ∈ L, ‖a y‖ ≤ R)
    (hM : M ≠ ⊤) (hb : ∀ t, μ.prod η (u ⁻¹' Metric.closedBall t (r + R)) ≤ M) (t : W) :
    η (b ⁻¹' Metric.closedBall t r) ≤ M / c := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inr hM), mul_comm]
  refine (mul_le_mul_right' hL _).trans ?_
  rw [← Measure.prod_prod]
  refine (measure_mono ?_).trans (hb t)
  rintro ⟨y,z⟩ ⟨hy, hz⟩
  change b z ∈ Metric.closedBall t r at hz
  change u (y,z) ∈ Metric.closedBall t (r + R)
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  rw [hs, add_sub_assoc, add_comm (a y)]
  exact (norm_add_le _ _).trans (add_le_add hz (ha y hy))

variable [MeasurableSpace W] [BorelSpace W]

/-- Tonelli with center t − a(y). No finiteness of μ Ω is needed. -/
theorem place_mass_bound (hs : ∀ y z, u (y,z) = a y + b z) (hu : Measurable u)
    (hb : ∀ t, η (b ⁻¹' Metric.closedBall t r) ≤ C)
    {Ω : Set Y} (hΩ : MeasurableSet Ω) (t : W) :
    μ.prod η {p | p.1 ∈ Ω ∧ u p ∈ Metric.closedBall t r} ≤ μ Ω * C := by
  have hm : MeasurableSet {p : Y × Z | p.1 ∈ Ω ∧ u p ∈ Metric.closedBall t r} :=
    (measurable_fst hΩ).inter (hu measurableSet_closedBall)
  rw [Measure.prod_apply hm, mul_comm, ← lintegral_indicator_const hΩ C]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy]
    refine (measure_mono ?_).trans (hb (t - a y))
    intro z hz
    have hz' : u (y,z) ∈ Metric.closedBall t r := hz.2
    change b z ∈ Metric.closedBall (t - a y) r
    rw [Metric.mem_closedBall, dist_eq_norm] at hz' ⊢
    rwa [hs, add_comm, ← sub_sub_eq_add_sub] at hz'
  · simp [Set.indicator, Set.preimage, hy]

/-- The same M works for every decomposition with a common global estimate
at radius r + R. Uniformity in the place needs a common c and R. -/
theorem deletePlace_of_volumeBoxBound (hs : ∀ y z, u (y,z) = a y + b z)
    (hu : Measurable u) (hc : 0 < c) (hL : c ≤ μ L) (ha : ∀ y ∈ L, ‖a y‖ ≤ R)
    (hb : VolumeBoxBound (μ.prod η) u) (r : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ M / c < ⊤ ∧
      (∀ t, μ.prod η (u ⁻¹' Metric.closedBall t (r + R)) ≤ M) ∧
      (∀ t, η (b ⁻¹' Metric.closedBall t r) ≤ M / c) ∧
      ∀ Ω : Set Y, MeasurableSet Ω → ∀ t,
        μ.prod η {p | p.1 ∈ Ω ∧ u p ∈ Metric.closedBall t r} ≤ μ Ω * (M / c) := by
  obtain ⟨M, hM, hbound⟩ := hb (r + R)
  have hd := deleted_ball_bound hs hc hL ha hM hbound
  exact ⟨M, hM, ENNReal.div_lt_top hM hc.ne', hbound, hd,
    fun _ hΩ => place_mass_bound hs hu hd hΩ⟩

end Manin
