import HilbertMixedCanonicalEstimate
import HilbertMixedHaarExistence
import HilbertMixedTraceExact

/-! §25, v1 lines 5669–5766. The measures and domains are chosen once
for the field, before the local tests, weights or ideals. The remaining
comparison with the common spectral expansion must use these normalizations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
attribute [local instance] adelicMeas adelicBorel axisAction addA mixedTorusAction
  mixedTorusVAdd mixedPlaneAction
open Oscillation

omit [IsTotallyReal F] in
theorem mixed_trace_outside (E : Finset P)
    (cover : ∀ w : P, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E) :
    ∀ w ∉ E, BallConductor (F:=F) w (mixedTraceChar w) 0 := by
  intro w hw
  have h := mixed_trace_exact w
  rw [mixed_different_support E cover w hw] at h
  exact h

variable (F) [Countable F]

theorem mixed_calibrated_estimate :
    ∃ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ) (μ : Measure Aˣ) (η : Measure A),
      (∀ w, (ν w).IsHaarMeasure) ∧ ρ.IsHaarMeasure ∧ μ.IsHaarMeasure ∧ η.IsAddHaarMeasure ∧
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) ∧
      ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) ∧
      μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) ∧
      η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
      ∃ (s : Set Aˣ) (t : Set A), MeasurableSet s ∧ MeasurableSet t ∧
      IsAddFundamentalDomain (Additive Fˣ) s μ ∧ IsAddFundamentalDomain F t η ∧
      ∀ (E : Finset P) (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w)
        (localExponent (differentIdeal ℤ (𝓞 F)) w)),
      (∀ w : P, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E) →
      Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs →
      (∀ w hw, MixedFamily w (L w hw)) → FourierOne →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : V → ℕ, (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) →
      ∀ (u : Set Aˣ) (v : Set A), IsAddFundamentalDomain (Additive Fˣ) u μ →
      IsAddFundamentalDomain F v η →
      mixedTraceIntegral μ η E L u v n K I = mixedTraceIntegral μ η E L s t n K I ∧
      ‖mixedTraceIntegral μ η E L u v n K I / (mixedDen E n:ℂ) -
        mixedBPlus n (mixedBProduct E mixedTraceChar L false) (mixedBProduct E mixedTraceChar L true) *
          (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
        C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  obtain ⟨ν,ρ,μ,η,hν,hρ,hμ,hη,h,hr,hm,ha⟩ := mixed_haar_exists F
  obtain ⟨⟨s,ms,hs⟩,⟨t,mt,ht⟩⟩ := mixed_axis_domains F
  refine ⟨ν,ρ,μ,η,hν,hρ,hμ,hη,h,hr,hm,ha,s,t,ms,mt,hs μ,ht η,?_⟩
  intro E L cover hD D hf ε hε
  have hc := mixed_trace_outside E cover
  have hb (w : P) (_ : w ∈ E) := mixed_trace_exact w
  obtain ⟨_,_,_,_,_,_,hbound⟩ := mixed_canonical_estimate ν ρ μ h hm η E L hr ha hc hb cover hD D hf
  obtain ⟨C,hC,heps⟩ := hbound ε hε
  refine ⟨C,hC,?_⟩
  intro n hn he K hK I hl hu cop u v a b
  exact ⟨mixed_trace_integral_independent ν ρ μ h hm η E L hr ha hc hb cover
      a b (hs μ) (ht η) n hn he I hl hu cop,
    (heps n hn he K hK I hl hu cop u v a b).2⟩

end QuadraticTwists.Hilbert.Hecke
