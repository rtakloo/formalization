import HilbertMixedUnitSigma

/-! §25. Transport local torus measures to the underlying field. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
attribute [local instance] mixedUnitBorel
variable {K : Type} [GroupWithZero K] [TopologicalSpace K] [HasContinuousInv₀ K]
    [T1Space K] [MeasurableSpace K] [BorelSpace K]

theorem mixed_unit_embedding (K : Type) [GroupWithZero K] [TopologicalSpace K]
    [HasContinuousInv₀ K] [T1Space K] [MeasurableSpace K] [BorelSpace K] :
    MeasurableEmbedding (Units.val : Kˣ → K) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding

theorem mixed_unit_transport (ν : Measure Kˣ) :
    MeasurePreserving Units.val ν ((ν.map Units.val).restrict {0}ᶜ) := by
  refine ⟨(mixed_unit_embedding K).measurable,?_⟩
  have h : (Units.val : Kˣ → K) ⁻¹' {0}ᶜ = Set.univ := by
    exact Set.eq_univ_of_forall fun x => x.ne_zero
  rw [(mixed_unit_embedding K).restrict_map, h, Measure.restrict_univ]

theorem mixed_unit_map_sigma (ν : Measure Kˣ) [SigmaFinite ν] :
    SigmaFinite (ν.map Units.val) := (mixed_unit_embedding K).sigmaFinite_map

end QuadraticTwists.Hilbert.Hecke
