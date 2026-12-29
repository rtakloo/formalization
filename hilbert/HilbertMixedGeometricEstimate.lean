import HilbertMixedOrbitSum

/-! §25. The normalized WT estimate for the entire series of local
products. Equality with an unfolded global kernel is a separate step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Oscillation NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
local notation "𝔇" => differentIdeal ℤ (𝓞 F)
local notation "P" => FinitePlace F

set_option maxHeartbeats 800000 in
theorem mixed_geometric_estimate
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent 𝔇 w))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)) [∀ w, SFinite (ν w)]
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ 𝔇 → w ∈ E)
    (hD : Ideal.absNorm 𝔇 = (NumberField.discr F).natAbs)
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent 𝔇 w))
    (D : ∀ w hw, MixedFamily w (L w hw))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : InfinitePlace F → ℕ, (∀ j, 3 ≤ n j) →
      (∀ j, Even (n j+1)) → (∀ j, MixedFourierLaw (n j)) →
      ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) →
      let f := mixedCellValue E τ L ν n (heckeExponents (S:=mixedPrimeSet E) (K:=K) I)
      Summable f ∧ ‖(∑' δ, f δ) / (mixedDen E n:ℂ) -
        mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
          C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  obtain ⟨C,hC,h⟩ := mixed_regular_error (S:=mixedPrimeSet E) E ν τ mass hc L
    (fun w => (mixed_prime_mem E w).mpr) inv hexc hε
  refine ⟨C,hC,?_⟩
  intro n hn he hf K hK I hl hu cop f
  let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
  obtain ⟨hs,hb⟩ := h n hn he hf K hK I hl hu
    (fun w hw => cop w ((mixed_prime_mem E w).mp hw))
  have hr : (fun t : Fˣ => f (some (t:F))) = mixedRawTerm E ν τ L n r :=
    funext (mixed_cell_value_regular E τ L ν n r)
  have ht := mixed_orbit_sum f (by rw [hr]; exact hs)
  have hm := mixed_geometric_main E τ L ν inv mass hc cover hD hexc D n hn hf he I hl hu cop
  refine ⟨ht.summable,?_⟩
  rw [ht.tsum_eq,add_div,← hm,add_sub_cancel_left]
  rw [hr]
  exact hb

end QuadraticTwists.Hilbert.Hecke
