import Manin.RelativePartition
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Proposition 9.2, Step 3. A joint measure comparison on a compact
open cell gives the slice mass at every parameter. This works for
a clopen subball as well as the entire chart. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {T N : Type*} [Group T] [Group N] [TopologicalSpace T] [TopologicalSpace N]
    [IsTopologicalGroup T] [IsTopologicalGroup N] {Ω : Set (T × N)}

theorem relative_slice_raw (hc : IsCompact Ω) (ho : IsOpen Ω) :
    IsLocallyConstant (fun t : T => {n : N | (t,n) ∈ Ω}) := by
  have he : (fun t : T => {n : N | (t,n) ∈ Ω}) = relativeSlice Ω ∘ (fun t => (t,1)) := by
    funext t
    simp [relativeSlice]
  rw [he]
  exact (relative_slice_locally_constant hc ho).comp_continuous
    (continuous_id.prodMk continuous_const)

variable [MeasurableSpace T] [MeasurableSpace N] {μ : Measure T} {ν : Measure N}
    [μ.IsOpenPosMeasure] [SFinite ν] {B : Set T} {C : ℝ≥0∞}

theorem relative_fixed_mass (hc : IsCompact Ω) (ho : IsOpen Ω)
    (hB : IsOpen B) (hfin : μ B ≠ ⊤)
    (hjoint : ∀ U : Set T, IsOpen U → U ⊆ B →
      (μ.prod ν) (Ω ∩ Prod.fst ⁻¹' U) = μ U * C)
    {t : T} (ht : t ∈ B) : ν {n : N | (t,n) ∈ Ω} = C := by
  let V := fun s : T => {n : N | (s,n) ∈ Ω}
  let U := B ∩ {s | V s = V t}
  have hu : IsOpen U := hB.inter ((relative_slice_raw hc ho).isClopen_fiber (V t)).isOpen
  have hs : U ⊆ B := inter_subset_left
  have hpos := hu.measure_pos μ ⟨t,ht,rfl⟩
  have hfinite : μ U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hs)
  have he : Ω ∩ Prod.fst ⁻¹' U = U ×ˢ V t := by
    ext ⟨s,n⟩
    change n ∈ V s ∧ s ∈ U ↔ s ∈ U ∧ n ∈ V t
    constructor
    · rintro ⟨hn,hu'⟩
      exact ⟨hu', (show V s = V t from hu'.2) ▸ hn⟩
    · rintro ⟨hu',hn⟩
      exact ⟨(show V s = V t from hu'.2).symm ▸ hn,hu'⟩
  have h := hjoint U hu hs
  rw [he, Measure.prod_prod] at h
  exact (ENNReal.mul_right_inj hpos.ne' hfinite).mp h

end Manin
