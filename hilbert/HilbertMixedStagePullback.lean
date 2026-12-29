import HilbertMixedAdeleTail
import HilbertMixedRealDensity
import HilbertMixedPairIntegral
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
open Oscillation
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (n : InfinitePlace F → ℕ) (δ : Option F)

def mixedAdeleTest (p : Aˣ × A) : ℂ :=
  mixedAdeleFinite E τ L r δ p *
    ∏ j : V, mixedRealRaw (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j))
      ((mellinRealUnit j p.1).val, realAxisCoord j p.2)

def mixedStageTest (y : (((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) × ((∀ w : T, fieldAt w.val) × (V → ℝ)))) : ℂ :=
  (∏ w : T, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal))
    ((y.1.1 w).val,y.2.1 w)) *
    ∏ j : V, mixedRealRaw (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j))
      ((y.1.2 j).val,y.2.2 j)

theorem mixed_stage_pullback (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0) :
    ∃ U : Finset P, E ⊆ U ∧ ∀ T : Finset P, U ⊆ T →
      mixedAdeleTest E τ L r n δ =
        ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)).indicator
          (mixedStageTest T E τ L r n δ ∘ (Prod.map (mixedIdeleProj T) (lineProj T))) := by
  obtain ⟨U,hE,hU⟩ := mixed_adele_tail E τ L r hc δ
  refine ⟨U,hE,fun T hT => ?_⟩
  funext p
  rw [mixedAdeleTest,hU T hT]
  by_cases hp : p ∈ ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A))
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,← prod_coe_sort T]
    rfl
  rw [Set.indicator_of_not_mem hp,Set.indicator_of_not_mem hp,zero_mul]

end QuadraticTwists.Hilbert.Hecke
