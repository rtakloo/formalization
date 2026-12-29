import HilbertMixedOrbitValue
import HilbertMixedWeightedSum
import HilbertMixedDivision

/-! §25, v1 lines 5700–5766. Take norms after integrating each regular
orbit with its character and normalizing by the common denominator.
The bound is uniform in the weights and the admissible Hecke ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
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
open Oscillation
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

include h hm hρ hη cover hc hb in
theorem mixed_orbit_estimate (hf : FourierOne) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : V → ℕ, (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) →
      let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
      let G := fun t : Fˣ => mixedAdeleTest E τ L r n (some (t:F))
      let J := fun t => (∫ p, G t p ∂μ.prod η) / (mixedDen E n:ℂ)
      (∀ t, Integrable (G t) (μ.prod η)) ∧
      Summable (fun t => ‖J t‖) ∧ (∑' t, ‖J t‖) ≤
        C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  let v := fun w : P => (ν w).map Units.val
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  obtain ⟨C,hC,bound⟩ := mixed_weighted_sum (S:=mixedPrimeSet E) E v τ mass hc L
    (fun w => (mixed_prime_mem E w).mpr) (fun w _ => mixed_field_dilation ν w) hb hε
  refine ⟨C,hC,?_⟩
  intro n hn he K hK I hl hu cop r G J
  have law (j) := mixed_fourier_law hf (n j) (le_trans (by decide : 1 ≤ 3) (hn j))
  obtain ⟨hs,ht⟩ := bound n hn he law K hK I hl hu
    (fun w hw => cop w ((mixed_prime_mem E w).mp hw))
  have hv := mixed_adele_value ν ρ μ h hm η E τ L r n hρ hη
    (mixed_different_support E cover) hc hb hn he
  let A := Real.sqrt (absDiscWW F) * zetaWW E
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (disc_bound F)) (zeta_bound E)
  have hle (t : Fˣ) : ‖J t‖ ≤ ‖mixedWeightedTerm E v τ L n r t‖ := by
    have eq : J t = mixedWeightedTerm E v τ L n r t / (A:ℂ) := by
      unfold J G
      rw [(hv (some (t:F))).2,mixed_cell_value_regular,mixedRawTerm,mixedWeightedTerm,
        mul_div_assoc,mixed_division E n hn he law t,← mul_div_assoc]
    rw [eq,norm_div,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact div_le_self (norm_nonneg _) ha
  have hj := Summable.of_nonneg_of_le (fun t => norm_nonneg (J t)) hle hs.norm
  exact ⟨fun t => (hv (some (t:F))).1,hj,(hj.tsum_le_tsum hle hs.norm).trans ht⟩

end QuadraticTwists.Hilbert.Hecke
