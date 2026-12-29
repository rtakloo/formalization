import HilbertMixedIdeleProjection
import HilbertMixedCylinderOpen
import HilbertGlobalHaar
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
variable (T : Finset (FinitePlace F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsMulLeftInvariant]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
include h hm

theorem mixed_pair_projection [SFinite μ] [SFinite η] :
    MeasurePreserving (Prod.map (mixedIdeleProj T) (lineProj T))
      ((μ.prod η).restrict ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)))
      (((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))).prod (η (stdBox F) • lineHaar T)) := by
  rw [← Measure.prod_restrict]
  exact (mixed_idele_projection T ν ρ μ h hm).prod (line_projection T η)

end QuadraticTwists.Hilbert.Hecke
