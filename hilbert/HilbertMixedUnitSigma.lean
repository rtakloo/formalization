import HilbertMixedIdeleBorel
import Mathlib.Topology.Algebra.IsOpenUnits

/-! §25. Sigma-finiteness of Haar measures on the local multiplicative groups. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] localMeas localBorel localProper mixedUnitCountable

theorem mixed_unit_sigma {K : Type} [GroupWithZero K] [TopologicalSpace K]
    [HasContinuousInv₀ K] [T1Space K] [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] (ρ : Measure Kˣ) [ρ.IsHaarMeasure] : SigmaFinite ρ := by
  letI : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  infer_instance

theorem mixed_finite_unit_sigma {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (ρ : Measure (fieldAt w)ˣ) [ρ.IsHaarMeasure] : SigmaFinite ρ :=
  mixed_unit_sigma ρ

theorem mixed_real_unit_sigma (ρ : Measure ℝˣ) [ρ.IsHaarMeasure] : SigmaFinite ρ :=
  mixed_unit_sigma ρ

end QuadraticTwists.Hilbert.Hecke
