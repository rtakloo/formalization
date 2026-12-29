import HilbertMixedWeightedTerm
import HilbertMixedWeightedLattice

/-! §25. Uniform regular estimate for the real-normalized signed products. -/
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

set_option maxHeartbeats 800000 in
include mass hc in
theorem mixed_weighted_sum (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : InfinitePlace F → ℕ), (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      (∀ j, MixedFourierLaw (n j)) → ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) →
      let f := mixedWeightedTerm E ν τ L n (heckeExponents (S:=S) (K:=K) I)
      Summable f ∧ (∑' t, ‖f t‖) ≤ C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  obtain ⟨B,hB,h⟩ := mixed_weighted_term E ν τ mass hc L bad inv hexc
  obtain ⟨e,he,hu,hp,_⟩ := mixed_shrink hε
  obtain ⟨D,hD,hd⟩ := h e he
  have hb : 0 < (Ideal.absNorm B:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hB)
  let r := Fintype.card (InfinitePlace F)
  refine ⟨mixedWeightedCost r D (Ideal.absNorm B:ℝ) e,
    (mixed_weighted_cost r hD hb he hu (le_refl 1) (le_refl 1)).1,?_⟩
  intro n hn even hf R hR I hl hr cop
  have hs (j) : 0 < mixedWeights n j := by unfold mixedWeights; positivity
  exact mixed_weighted_lattice (mixedWeights n) hs B I _ hD hb he hu hp hR hl hr
    (hd n hn even hf R hR I hl hr cop)

end QuadraticTwists.Hilbert.Hecke
