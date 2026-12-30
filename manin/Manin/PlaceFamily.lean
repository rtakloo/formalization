import Manin.DeletePlace

/-! Corollary 3.4. A uniform estimate on a family of places and a separate bound at each exceptional place. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {ν : Measure X} {u : X → W} {μ : Measure Y} {η : Measure Z} [SFinite η]
    {a : Y → W} {b : Z → W} {L : Set Y} {r R : ℝ} {c M : ℝ≥0∞}

/-- Transport the estimate to the original space. The numerator M
is a bound on that space, independent of the choice of splitting. -/
theorem place_bound_of_map (e : X ≃ᵐ (Y × Z)) (he : ν.map e = μ.prod η)
    (hs : ∀ y z, u (e.symm (y,z)) = a y + b z)
    (hu : Measurable u) (hc : 0 < c) (hL : c ≤ μ L) (ha : ∀ y ∈ L, ‖a y‖ ≤ R)
    (hM : M ≠ ⊤) (hb : ∀ t, ν (u ⁻¹' Metric.closedBall t (r + R)) ≤ M)
    {Ω : Set Y} (hΩ : MeasurableSet Ω) (t : W) :
    ν {x | (e x).1 ∈ Ω ∧ u x ∈ Metric.closedBall t r} ≤ μ Ω * (M / c) := by
  have hb' : ∀ w, μ.prod η ((u ∘ e.symm) ⁻¹' Metric.closedBall w (r + R)) ≤ M := by
    intro w
    rw [← he, e.map_apply]
    simpa only [Set.preimage, Set.mem_setOf_eq, Function.comp_apply, e.symm_apply_apply] using hb w
  have hd := deleted_ball_bound (u := u ∘ e.symm) hs hc hL ha hM hb'
  have h := place_mass_bound (u := u ∘ e.symm) (μ := μ) hs
    (hu.comp e.symm.measurable) hd hΩ t
  rw [← he, e.map_apply] at h
  simpa only [Set.preimage, Set.mem_setOf_eq, Function.comp_apply, e.symm_apply_apply] using h

/-- Corollary 3.4 at a family of places. For good places, take L v to be
the integral points and R = 0. Only the lower bound c must be uniform. -/
theorem uniform_place_bound {ι : Type*} {Y Z : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] [∀ v, MeasurableSpace (Z v)]
    {μ : ∀ v, Measure (Y v)} {η : ∀ v, Measure (Z v)} [∀ v, SFinite (η v)]
    {a : ∀ v, Y v → W} {b : ∀ v, Z v → W} {L : ∀ v, Set (Y v)}
    (e : ∀ v, X ≃ᵐ (Y v × Z v)) (he : ∀ v, ν.map (e v) = (μ v).prod (η v))
    (hs : ∀ v y z, u ((e v).symm (y,z)) = a v y + b v z)
    (hu : Measurable u) (hb : VolumeBoxBound ν u) (hc : 0 < c)
    (hL : ∀ v, c ≤ μ v (L v)) (ha : ∀ v, ∀ y ∈ L v, ‖a v y‖ ≤ R) (r : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ v (Ω : Set (Y v)), MeasurableSet Ω → ∀ t,
      ν {x | (e v x).1 ∈ Ω ∧ u x ∈ Metric.closedBall t r} ≤ μ v Ω * M := by
  obtain ⟨M, hM, hbound⟩ := hb (r + R)
  exact ⟨M / c, (ENNReal.div_lt_top hM hc.ne').ne, fun v _ hΩ =>
    place_bound_of_map (e v) (he v) (hs v) hu hc (hL v) (ha v) hM hbound hΩ⟩

/-- Some norm sublevel has positive measure even when μ is infinite. -/
theorem exists_positive_bounded_set (hμ : μ ≠ 0) (ha : Measurable a) :
    ∃ (L : Set Y) (c : ℝ≥0∞) (R : ℝ), MeasurableSet L ∧ 0 < c ∧ c ≠ ⊤ ∧
      c ≤ μ L ∧ ∀ y ∈ L, ‖a y‖ ≤ R := by
  let s : ℕ → Set Y := fun n => {y | ‖a y‖ ≤ (n : ℝ)}
  have hall : (⋃ n, s n) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖a y‖
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hpos : μ (⋃ n, s n) ≠ 0 := by rwa [hall, Measure.measure_univ_ne_zero]
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos
  exact ⟨s n, min 1 (μ (s n)), n, measurableSet_le ha.norm measurable_const,
    lt_min zero_lt_one hn, ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _),
    min_le_right _ _, fun _ hy => hy⟩

/-- At a fixed exceptional place the constant may depend on its local data. -/
theorem exceptional_place_bound (e : X ≃ᵐ (Y × Z)) (he : ν.map e = μ.prod η)
    (hs : ∀ y z, u (e.symm (y,z)) = a y + b z) (hu : Measurable u)
    (hb : VolumeBoxBound ν u) (hμ : μ ≠ 0) (ha : Measurable a) (r : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ Ω : Set Y, MeasurableSet Ω → ∀ t,
      ν {x | (e x).1 ∈ Ω ∧ u x ∈ Metric.closedBall t r} ≤ μ Ω * M := by
  obtain ⟨L, c, R, _, hc, _, hL, haL⟩ := exists_positive_bounded_set hμ ha
  obtain ⟨M, hM, hbound⟩ := hb (r + R)
  exact ⟨M / c, (ENNReal.div_lt_top hM hc.ne').ne, fun _ hΩ =>
    place_bound_of_map e he hs hu hc hL haL hM hbound hΩ⟩

end Manin
