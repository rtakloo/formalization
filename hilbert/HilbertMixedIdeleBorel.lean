import HilbertMixedIdeleLift
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
variable (T : Finset (FinitePlace F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem mixedUnitBorel {K : Type} [GroupWithZero K] [TopologicalSpace K]
    [HasContinuousInv₀ K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K), ← borel_comap,
    ← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]

def mixedIdeleMeas : MeasurableSpace Aˣ := borel _
attribute [local instance] mixedIdeleMeas

theorem mixedIdeleBorel : BorelSpace Aˣ := ⟨rfl⟩

attribute [local instance] mixedIdeleBorel localMeas localBorel localProper mixedUnitBorel

variable [IsTotallyReal F]

theorem mixedUnitCountable {K : Type} [GroupWithZero K] [TopologicalSpace K]
    [HasContinuousInv₀ K] [SecondCountableTopology K] : SecondCountableTopology Kˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
attribute [local instance] mixedUnitCountable

theorem mixed_idele_meas : Measurable (mixedIdeleProj T) :=
  (mixed_idele_continuous T).measurable

end QuadraticTwists.Hilbert.Hecke
