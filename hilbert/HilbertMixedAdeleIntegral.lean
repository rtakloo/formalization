import HilbertMixedStageMeas

/-! §25. For each orbit, reduce the actual adelic integral and its
integrability to every sufficiently large finite stage. The stage
uses local unit groups, and the real test carries no density. -/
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
open Oscillation
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (n : InfinitePlace F → ℕ) (δ : Option F)

theorem mixed_adele_integral
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (he : ∀ j, Even (n j+1)) :
    ∃ U : Finset P, E ⊆ U ∧ ∀ T : Finset P, U ⊆ T →
      let m := (((Measure.pi (fun w : T => ν w.val)).prod (Measure.pi (fun _ : V => ρ))).prod (η (stdBox F) • lineHaar T))
      (Integrable (mixedAdeleTest E τ L r n δ) (μ.prod η) ↔
        Integrable (mixedStageTest T E τ L r n δ) m) ∧
      (∫ p, mixedAdeleTest E τ L r n δ p ∂μ.prod η) =
        ∫ y, mixedStageTest T E τ L r n δ y ∂m := by
  have ht (w : P) : Continuous (τ w) := by
    by_cases hw : w ∈ E
    · exact (conductor_character w (hb w hw)).1
    exact (conductor_character w (hc w hw)).1
  obtain ⟨U,hE,hU⟩ := mixed_stage_pullback E τ L r n δ hc
  refine ⟨U,hE,fun T hT => ?_⟩
  rw [hU T hT]
  exact mixed_pair_integral T ν ρ μ h hm η _
    (mixed_stage_meas T E τ L r n δ ht he).aestronglyMeasurable

end QuadraticTwists.Hilbert.Hecke
