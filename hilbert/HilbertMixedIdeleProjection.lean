import HilbertMixedWindowMass
import HilbertMixedUnitSigma
import HilbertMulHaarProjection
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
include h hm

theorem mixed_idele_projection :
    MeasurePreserving (mixedIdeleProj T) (μ.restrict (mixedCylinder T))
      ((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))) := by
  letI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w _
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => mixed_finite_unit_sigma w.val _
  letI : SigmaFinite ρ := mixed_real_unit_sigma _
  letI : MeasurableMul Aˣ := by
    constructor
    · intro x; exact (continuous_const.mul continuous_id).measurable
    · intro x; exact (continuous_id.mul continuous_const).measurable
  letI : (Measure.pi (fun w : T => ν w.val)).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  letI : (Measure.pi (fun _ : V => ρ)).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  have hv := mixed_window_mass T ν ρ h
  obtain ⟨hp,hf⟩ := mixed_window_bounds (F:=F) ρ
  refine mul_haar_projection μ _ _ _ (mixed_idele_meas T) (mixed_idele_lift T)
    (mixedIdeleWindow T) (mixed_window_open T) ?_ ?_ ?_ ?_
  · exact nonempty_of_measure_ne_zero (hv.trans_ne hp)
  · exact hv.trans_ne hp
  · exact hv.trans_ne hf
  rw [mixed_window_preimage,hm,hv]

end QuadraticTwists.Hilbert.Hecke
