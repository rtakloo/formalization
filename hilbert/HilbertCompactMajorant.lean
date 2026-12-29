import HilbertRealTopology

/-! §24. The finite support condition in the bound on the geometric
kernel. One compact set contains the supports for all translates indexed
by a compact set of pairs. Combine it with the real decay estimate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {f : G → ℂ}

theorem compact_majorant [IsTopologicalGroup G] [T2Space G] [OpensMeasurableSpace G]
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) (hs : HasCompactSupport f) :
    PairMajorant μ f := by
  intro C hc
  let T := fun z : (G × G) × G => z.1.1 * z.2 * z.1.2⁻¹
  have ht : Continuous T := by unfold T; fun_prop
  let K := T '' (C ×ˢ tsupport f)
  have hk : IsCompact K := (hc.prod hs).image ht
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hs).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨K.indicator (fun _ => |B|), ?_, ?_⟩
  · rw [integrable_indicator_iff hk.measurableSet]
    exact integrableOn_const.mpr (Or.inr hk.measure_lt_top)
  intro z hz g
  by_cases he : f (z.1⁻¹ * (g * z.2)) = 0
  · rw [he, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hmem : z.1⁻¹ * (g * z.2) ∈ tsupport f :=
    subset_closure (show _ ∈ Function.support f from he)
  have hg : g ∈ K := ⟨(z,z.1⁻¹ * (g * z.2)),⟨hz,hmem⟩,by simp [T]⟩
  rw [Set.indicator_of_mem hg]
  exact (hB _ hmem).trans (le_abs_self _)

theorem PairMajorant.prod {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {ν : Measure H} [SFinite ν] {g : H → ℂ} (hf : PairMajorant μ f) (hg : PairMajorant ν g) :
    PairMajorant (μ.prod ν) (fun z => f z.1 * g z.2) := by
  intro C hc
  let p := fun z : (G × H) × (G × H) => (z.1.1,z.2.1)
  let q := fun z : (G × H) × (G × H) => (z.1.2,z.2.2)
  have hp : Continuous p := by unfold p; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  obtain ⟨A,ha,hA⟩ := hf _ (hc.image hp)
  obtain ⟨B,hb,hB⟩ := hg _ (hc.image hq)
  refine ⟨_,ha.mul_prod hb,?_⟩
  intro z hz a
  have h₁ := hA _ (Set.mem_image_of_mem p hz) a.1
  have h₂ := hB _ (Set.mem_image_of_mem q hz) a.2
  rw [norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

end QuadraticTwists.Hilbert.Hecke
