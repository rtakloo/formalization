import HilbertMixedPairProjection
import HilbertMixedIdeleSigma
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
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
include h hm

theorem mixed_pair_integral (f : (((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) × ((∀ w : T, fieldAt w.val) × (V → ℝ))) → ℂ)
    (hf : AEStronglyMeasurable f (((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))).prod (η (stdBox F) • lineHaar T))) :
    let g := ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)).indicator (f ∘ (Prod.map (mixedIdeleProj T) (lineProj T)))
    (Integrable g (μ.prod η) ↔ Integrable f (((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))).prod (η (stdBox F) • lineHaar T))) ∧
    (∫ p, g p ∂μ.prod η) = ∫ y, f y ∂(((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))).prod (η (stdBox F) • lineHaar T)) := by
  letI := adelic_sigma F
  letI := mixed_idele_sigma_finite μ
  have hp := mixed_pair_projection T ν ρ μ h hm η
  have hw : MeasurableSet ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)) :=
    (mixed_cylinder_open T).measurableSet.prod (cylinder_open T).measurableSet
  dsimp only
  rw [integrable_indicator_iff hw,integral_indicator hw]
  refine ⟨hp.integrable_comp hf,?_⟩
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

end QuadraticTwists.Hilbert.Hecke
