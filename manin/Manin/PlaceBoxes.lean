import Manin.PlaceFamily

/-! Corollary 3.4. Positive reference masses tending to one have a
common lower bound. Extend the estimate to any bounded shape. -/

namespace Manin

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem uniform_reference_mass {ι : Type*} {m : ι → ℝ≥0∞}
    (hp : ∀ i, 0 < m i) (ht : Tendsto m cofinite (𝓝 1)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ i, c ≤ m i := by
  have hh : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
  have hu : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
  have hf : {i | (2 : ℝ≥0∞)⁻¹ < m i}ᶜ.Finite := ht.eventually (lt_mem_nhds hu)
  classical
  let s := insert (2 : ℝ≥0∞)⁻¹ (hf.toFinset.image m)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hm := s.min'_mem hs
  refine ⟨s.min' hs, ?_, fun i => ?_⟩
  · rcases Finset.mem_insert.mp hm with h | h
    · exact h.symm ▸ hh
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact hj ▸ hp j
  by_cases h : (2 : ℝ≥0∞)⁻¹ < m i
  · exact (s.min'_le _ (Finset.mem_insert_self _ _)).trans h.le
  exact s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m
    (hf.mem_toFinset.mpr h)))

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {ν : Measure X} {u : X → W}

theorem uniform_place_boxes {ι : Type*} {Y Z : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] [∀ v, MeasurableSpace (Z v)]
    {μ : ∀ v, Measure (Y v)} {η : ∀ v, Measure (Z v)} [∀ v, SFinite (η v)]
    {a : ∀ v, Y v → W} {b : ∀ v, Z v → W} {L : ∀ v, Set (Y v)}
    (e : ∀ v, X ≃ᵐ (Y v × Z v)) (he : ∀ v, ν.map (e v) = (μ v).prod (η v))
    (hs : ∀ v y z, u ((e v).symm (y,z)) = a v y + b v z)
    (hu : Measurable u) (hb : VolumeBoxBound ν u)
    (hp : ∀ v, 0 < μ v (L v)) (ht : Tendsto (fun v => μ v (L v)) cofinite (𝓝 1))
    (ha : ∀ v, ∀ y ∈ L v, a v y = 0) {B : Set W} (hB : Bornology.IsBounded B) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ v (Ω : Set (Y v)), MeasurableSet Ω → ∀ t,
      ν {x | (e v x).1 ∈ Ω ∧ u x - t ∈ B} ≤ μ v Ω * M := by
  obtain ⟨r,hr⟩ := hB.subset_closedBall 0
  obtain ⟨c,hc,hL⟩ := uniform_reference_mass hp ht
  obtain ⟨M,hM,h⟩ := uniform_place_bound (L := L) (R := 0) e he hs hu hb hc hL
    (fun v y hy => by simp [ha v y hy]) r
  refine ⟨M,hM,fun v Ω hΩ t => (measure_mono ?_).trans (h v Ω hΩ t)⟩
  rintro x ⟨hx,hx'⟩
  exact ⟨hx, by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hr hx'⟩

end Manin
