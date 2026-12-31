import Manin.RelativeFixed
import Mathlib.Topology.Separation.Profinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Proposition 9.2. The joint Haar law on a compact open chart
determines the law of the transverse coordinate on every fixed slice. -/

namespace Manin
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [CompactSpace Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]

theorem relative_clopen_ext {σ τ : Measure Y} [IsFiniteMeasure σ]
    (h : ∀ C : Set Y, IsClopen C → σ C = τ C) : σ = τ := by
  refine ext_of_generate_finite {C : Set Y | IsClopen C}
    (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    ?_ (fun C hc => h C hc) (h univ isClopen_univ)
  intro C hC D hD _
  exact IsClopen.inter hC hD

variable {T N : Type*} [Group T] [Group N] [TopologicalSpace T] [TopologicalSpace N]
    [IsTopologicalGroup T] [IsTopologicalGroup N] {Ω : Set (T × N)}
    [MeasurableSpace T] [OpensMeasurableSpace T] [MeasurableSpace N]
    {μ : Measure T} {ν : Measure N} [μ.IsOpenPosMeasure] [SFinite ν]
    {B : Set T} {σ : Measure Y} [IsFiniteMeasure σ]

theorem relative_fixed_haar (hc : IsCompact Ω) (ho : IsOpen Ω)
    (hB : IsOpen B) (hfin : μ B ≠ ⊤)
    (y : T × N → Y) (hy : Continuous y) (hm : Measurable y)
    (hj : ((μ.prod ν).restrict Ω).map (fun p => (p.1,y p)) = (μ.restrict B).prod σ)
    {t : T} (ht : t ∈ B) :
    (ν.restrict {n : N | (t,n) ∈ Ω}).map (fun n => y (t,n)) = σ := by
  symm
  apply relative_clopen_ext
  intro C hC
  have hmc := hC.isOpen.measurableSet
  have hmeas : Measurable (fun n : N => y (t,n)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmeas hmc,Measure.restrict_apply (hmeas hmc),inter_comm]
  let D := Ω ∩ y ⁻¹' C
  have hd : IsCompact D := hc.inter_right (hC.isClosed.preimage hy)
  have hd' : IsOpen D := ho.inter (hC.isOpen.preimage hy)
  have hlaw (U : Set T) (hu : IsOpen U) (hs : U ⊆ B) :
      (μ.prod ν) (D ∩ Prod.fst ⁻¹' U) = μ U * σ C := by
    let Φ := fun p : T × N => (p.1,y p)
    have hΦ : Measurable Φ := measurable_fst.prodMk hm
    have hu' := hu.measurableSet.prod hmc
    have hx : D ∩ Prod.fst ⁻¹' U = Φ ⁻¹' (U ×ˢ C) ∩ Ω := by
      ext p
      change (p ∈ Ω ∧ y p ∈ C) ∧ p.1 ∈ U ↔ (p.1 ∈ U ∧ y p ∈ C) ∧ p ∈ Ω
      exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩, fun h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩⟩
    rw [hx, ← Measure.restrict_apply (hΦ hu'), ← Measure.map_apply hΦ hu']
    change ((μ.prod ν).restrict Ω).map (fun p => (p.1,y p)) (U ×ˢ C) = _
    rw [hj,Measure.prod_prod,Measure.restrict_apply hu.measurableSet,inter_eq_left.mpr hs]
  exact (relative_fixed_mass hd hd' hB hfin hlaw ht).symm

end Manin
