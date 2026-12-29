import HilbertMixedDomainValue

/-! §25, v1 lines 5673–5766. Divide the two special cells separately,
then identify and bound the normalized signed regular contribution.
The geometric integral has no spectral interpretation assumed here. -/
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
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))


variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
  (D : ∀ w hw, MixedFamily w (L w hw))

include h hm hρ hη hc hb cover hD D

theorem mixed_domain_estimate {s : Set Aˣ} {t : Set A}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (hp : ∀ y, mixedDomainChar τ (ι y) = 1) (hf : FourierOne) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : InfinitePlace F → ℕ, (∀ j, 3 ≤ n j) →
      (∀ j, Even (n j+1)) → ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) →
      let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
      let v := fun w : P => (ν w).map Units.val
      let J := mixedCellValue E τ L v n r
      let Z := ∫ p in s ×ˢ t, mixedDomainChar τ p.2 * (∑' q : RationalPGL F,
        eulerTest n r E (originalTests E τ L)
          (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 (mixedDomainDelta E τ L))) ∂μ.prod η
      let m := (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)
      let R := Z / (mixedDen E n:ℂ) -
        mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) * m
      (∀ b : Bool, J (if b then some 0 else none) / (mixedDen E n:ℂ) =
        (if b then mixedInfinitySign n else 1) * mixedBProduct E τ L b * m) ∧
      R = (∑' u : Fˣ, mixedRawTerm E v τ L n r u) / (mixedDen E n:ℂ) ∧
      ‖R‖ ≤ C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  haveI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w (ν w)
  let v := fun w : P => (ν w).map Units.val
  haveI : ∀ w, SigmaFinite (v w) := fun w => mixed_unit_map_sigma (ν w)
  have inv (w : P) (_ : w ∉ E) := mixed_field_dilation ν w
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  obtain ⟨C,hC,hbound⟩ := mixed_geometric_estimate E τ L v inv mass hc cover hD hb D hε
  refine ⟨C,hC,?_⟩
  intro n hn he K hK I hl hu cop r v' J Z m R
  have law (j : V) := mixed_fourier_law hf (n j) (le_trans (by decide : 1 ≤ 3) (hn j))
  obtain ⟨_,_,hsum,hZ⟩ := mixed_domain_value ν ρ μ h hm η E τ L n hρ hη
    (mixed_different_support E cover) hc hb hn he hs ht hp
    (S:=mixedPrimeSet E) (fun w => (mixed_prime_mem E w).mpr) I hl hu
    (fun w hw => cop w ((mixed_prime_mem E w).mp hw))
  have hspecial (b : Bool) : J (if b then some 0 else none) / (mixedDen E n:ℂ) =
      (if b then mixedInfinitySign n else 1) * mixedBProduct E τ L b * m := by
    unfold J v' r
    rw [mixed_cell_value_special E τ L _ _ _ hn he b,
      mixed_finite_main E τ L v inv mass hc cover hD hb D I hl hu cop b]
    exact mixed_main_division E n hn law he b _ _
  refine ⟨hspecial,?_,?_⟩
  · change Z = J none + J (some 0) + ∑' u : Fˣ, mixedRawTerm E v τ L n r u at hZ
    unfold R
    rw [hZ,add_div,add_div]
    have h0 := hspecial false
    have h1 := hspecial true
    simp only [Bool.false_eq_true,if_false,if_true,one_mul] at h0 h1
    rw [h0,h1,mixedBPlus,add_mul,add_sub_cancel_left]
  · have ha := (hbound n hn he law K hK I hl hu cop).2
    rw [hsum.tsum_eq] at ha
    exact ha

end QuadraticTwists.Hilbert.Hecke
