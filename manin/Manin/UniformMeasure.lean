import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.Tactic.Linarith

/-! A uniform limit on measurable sets of complex measures is countably
additive. The directed index may be the finite subsets of the places. -/

namespace Manin

open MeasureTheory Filter Topology
open scoped Function

variable {X ι : Type*} [MeasurableSpace X] [SemilatticeSup ι]

def UniformSetLimit (m : ι → ComplexMeasure X) (M : Set X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s : Set X, MeasurableSet s → ‖m i s - M s‖ ≤ ε

def UniformSetCauchy (m : ι → ComplexMeasure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ s : Set X, MeasurableSet s →
    ‖m i s - m j s‖ ≤ ε

variable {m : ι → ComplexMeasure X} {M : Set X → ℂ}

theorem tendsto_of_uniformSetLimit (h : UniformSetLimit m M) {s : Set X}
    (hs : MeasurableSet s) : Tendsto (fun i => m i s) atTop (𝓝 (M s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h _ (half_pos hε)] with i hi
  rw [dist_eq_norm]
  exact (hi s hs).trans_lt (half_lt_self hε)

variable [Nonempty ι]

/-- A finite partial sum is a single measurable union, so the error
does not grow with the size of the finite subset. -/
theorem hasSum_of_uniformSetLimit (h : UniformSetLimit m M) {f : ℕ → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i => M (f i)) (M (⋃ i, f i)) := by
  let U (s : Finset ℕ) := ⋃ i : s, f i
  have hU (s : Finset ℕ) : MeasurableSet (U s) := MeasurableSet.iUnion fun i => hf i
  have he (i : ι) (s : Finset ℕ) : m i (U s) = ∑ j ∈ s, m i (f j) := by
    have hd' : Pairwise (Disjoint on (fun j : s => f j)) :=
      fun _ _ hne => hd (Subtype.val_injective.ne hne)
    unfold U
    rw [VectorMeasure.of_disjoint_iUnion (f := fun j : s => f j)
      (fun j => hf j) hd', tsum_fintype]
    exact s.sum_coe_sort (fun j => m i (f j))
  have hM (s : Finset ℕ) : M (U s) = ∑ j ∈ s, M (f j) := by
    apply tendsto_nhds_unique (tendsto_of_uniformSetLimit h (hU s))
    exact (tendsto_finset_sum s fun j _ => tendsto_of_uniformSetLimit h (hf j)).congr'
      (Eventually.of_forall fun i => (he i s).symm)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε / 3 := by linarith
  obtain ⟨i, hi⟩ := (h _ h3).exists
  filter_upwards [Metric.tendsto_nhds.mp ((m i).m_iUnion hf hd) _ h3] with s hs
  change dist (∑ j ∈ s, M (f j)) (M (⋃ j, f j)) < ε
  rw [← hM s]
  have h1 : dist (M (U s)) (m i (U s)) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hi _ (hU s)
  have h2 : dist (m i (U s)) (m i (⋃ j, f j)) < ε / 3 := by rwa [he]
  have h4 : dist (m i (⋃ j, f j)) (M (⋃ j, f j)) ≤ ε / 3 := by
    rw [dist_eq_norm]
    exact hi _ (MeasurableSet.iUnion hf)
  exact (dist_triangle _ (m i (U s)) _).trans_lt
    ((add_le_add le_rfl (dist_triangle _ (m i (⋃ j, f j)) _)).trans_lt (by linarith))

theorem exists_complexMeasure_of_uniformSetLimit (h : UniformSetLimit m M) :
    ∃ μ : ComplexMeasure X, ∀ s, MeasurableSet s → μ s = M s := by
  classical
  have he : M ∅ = 0 := by
    apply tendsto_nhds_unique (tendsto_of_uniformSetLimit h MeasurableSet.empty)
    simp
  let μ : ComplexMeasure X := {
    measureOf' := fun s => if MeasurableSet s then M s else 0
    empty' := by simp [he]
    not_measurable' := fun _ hs => if_neg hs
    m_iUnion' := by
      intro f hf hd
      simpa only [if_pos (hf _), if_pos (MeasurableSet.iUnion hf)] using
        hasSum_of_uniformSetLimit h hf hd
  }
  exact ⟨μ, fun s hs => if_pos hs⟩

theorem exists_complexMeasure_of_uniformSetCauchy (hc : UniformSetCauchy m) :
    ∃ μ : ComplexMeasure X, UniformSetLimit m μ := by
  have hp (s : Set X) : ∃ z : ℂ, Tendsto (fun i => m i s) atTop (𝓝 z) := by
    by_cases hs : MeasurableSet s
    · apply cauchySeq_tendsto_of_complete
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := hc _ (half_pos hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      exact (hN i hi j hj s hs).trans_lt (half_lt_self hε)
    · refine ⟨0, ?_⟩
      simp only [VectorMeasure.not_measurable _ hs]
      exact tendsto_const_nhds
  choose M hM using hp
  have hu : UniformSetLimit m M := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc _ hε
    filter_upwards [eventually_ge_atTop N] with i hi s hs
    apply le_of_tendsto (tendsto_const_nhds.sub (hM s)).norm
    exact (eventually_ge_atTop N).mono fun j hj => hN i hi j hj s hs
  obtain ⟨μ, hμ⟩ := exists_complexMeasure_of_uniformSetLimit hu
  refine ⟨μ, fun ε hε => ?_⟩
  filter_upwards [hu _ hε] with i hi s hs
  rw [hμ s hs]
  exact hi s hs

end Manin
