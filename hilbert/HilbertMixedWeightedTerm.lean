import HilbertMixedSignedSupport
import HilbertMixedSignedProduct
import HilbertMixedWeightLoss

/-! §25. Normalized regular summands before counting. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

variable {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedWeightedTerm (n : InfinitePlace F → ℕ) (r : Places S K → ℕ) (t : Fˣ) :=
  mixedSignedFinite E ν τ L r t * mixedSignedArch n t

set_option maxHeartbeats 800000 in
include mass hc in
theorem mixed_weighted_term (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) :
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧ ∀ e : ℝ, 0 < e → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (n : InfinitePlace F → ℕ), (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      (∀ j, MixedFourierLaw (n j)) → ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) → ∀ t : Fˣ,
      let A := mixedWeightedTerm E ν τ L n (heckeExponents (S:=S) (K:=K) I) t
      (A ≠ 0 → (t:F) ∈ (1:J)/((B * I : Ideal (𝓞 F)):J)) ∧
      ‖A‖ ≤ D * Real.sqrt K * (Ideal.absNorm I:ℝ)^(1/2+e) *
        ∏ j, (max 1 |mixedCoords (mixedWeights n) t j|)^(e-2) := by
  obtain ⟨B,hB,hb⟩ := mixed_signed_support E ν τ mass hc L bad inv hexc
  obtain ⟨C,hC,ha⟩ := mixed_signed_product (F:=F)
  refine ⟨B,hB,?_⟩
  intro e he
  obtain ⟨D,hD,hd⟩ := hb e he
  refine ⟨D*C*2^e,by positivity,?_⟩
  intro n hn even hf R hR I hl hu cop t
  obtain ⟨hs,hs'⟩ := hd R I hl hu cop t
  have h1 := ha n hn even hf t
  rw [hR] at h1
  refine ⟨fun h => hs (left_ne_zero_of_mul h),?_⟩
  dsimp only [mixedWeightedTerm]
  rw [norm_mul]
  refine (mul_le_mul hs' h1 (norm_nonneg _) (by positivity)).trans ?_
  have hw (j) : 1 ≤ mixedWeights n j := by unfold mixedWeights; simp
  have H := mul_le_mul_of_nonneg_left (mixed_weight_loss (mixedWeights n) hw t he)
    (show 0 ≤ D*C*Real.sqrt R*(Ideal.absNorm I:ℝ)^(1/2+e) by positivity)
  convert H using 1 <;> ring

end QuadraticTwists.Hilbert.Hecke
