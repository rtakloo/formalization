import HilbertMixedTraceDiagonal
import HilbertMixedDomainEstimate

/-! §25, v1 lines 5669–5766. A single pair of measurable domains works
for all weights and ideals. The geometric value with the diagonal trace
character is independent of both choices by the common orbit sum. -/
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
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
open Oscillation
attribute [local instance] axisAction addA mixedTorusAction mixedTorusVAdd mixedPlaneAction
local notation "ι" => algebraMap F A
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))


variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (mixedTraceChar w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
  (D : ∀ w hw, MixedFamily w (L w hw))

def mixedTraceIntegral (s : Set Aˣ) (t : Set A) (n : V → ℕ)
    (K : ℝ) (I : Ideal (𝓞 F)) : ℂ :=
  let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
  ∫ p in s ×ˢ t, mixedDomainChar mixedTraceChar p.2 * (∑' q : RationalPGL F,
    eulerTest n r E (originalTests E mixedTraceChar L)
      (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 (mixedDomainDelta E mixedTraceChar L))) ∂μ.prod η

include h hm hρ hη hc hb cover

theorem mixed_trace_integral_independent {s s' : Set Aˣ} {t t' : Set A}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (hs' : IsAddFundamentalDomain (Additive Fˣ) s' μ) (ht' : IsAddFundamentalDomain F t' η)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1))
    {K : ℝ} (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) :
    mixedTraceIntegral μ η E L s t n K I = mixedTraceIntegral μ η E L s' t' n K I := by
  have val {u : Set Aˣ} {v : Set A}
      (a : IsAddFundamentalDomain (Additive Fˣ) u μ) (b : IsAddFundamentalDomain F v η) :=
    (mixed_domain_value ν ρ μ h hm η E mixedTraceChar L n hρ hη
      (mixed_different_support E cover) hc hb hn he a b mixed_trace_diagonal
      (S:=mixedPrimeSet E) (fun w => (mixed_prime_mem E w).mpr) I hl hu
      (fun w hw => cop w ((mixed_prime_mem E w).mp hw))).2.2.1
  exact (val hs ht).unique (val hs' ht')

include hD D in
theorem mixed_canonical_estimate (hf : FourierOne) :
    ∃ (s : Set Aˣ) (t : Set A), MeasurableSet s ∧ MeasurableSet t ∧
      IsAddFundamentalDomain (Additive Fˣ) s μ ∧ IsAddFundamentalDomain F t η ∧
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
  obtain ⟨⟨s,ms,hs⟩,⟨t,mt,ht⟩⟩ := mixed_axis_domains F
  refine ⟨s,t,ms,mt,hs μ,ht η,?_⟩
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := mixed_domain_estimate ν ρ μ h hm η E mixedTraceChar L
    hρ hη hc hb cover hD D (hs μ) (ht η) mixed_trace_diagonal hf hε
  refine ⟨C,hC,?_⟩
  intro n hn he K hK I hl hu cop u v a b
  have eq := mixed_trace_integral_independent ν ρ μ h hm η E L hρ hη hc hb cover
    a b (hs μ) (ht η) n hn he I hl hu cop
  refine ⟨eq,?_⟩
  rw [eq]
  exact (hbound n hn he K hK I hl hu cop).2.2

end QuadraticTwists.Hilbert.Hecke
