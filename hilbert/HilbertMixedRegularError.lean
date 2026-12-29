import HilbertMixedWeightedSum
import HilbertMixedDivision

/-! §25. Uniform regular estimate for the real-normalized signed products. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Oscillation Real NumberField IsDedekindDomain MeasureTheory Finset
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

def mixedRawTerm (n : InfinitePlace F → ℕ) (r : Places S K → ℕ) (t : Fˣ) :=
  mixedSignedFinite E ν τ L r t *
    ∏ j, mixedArch (n j) (some (arch IsTotallyReal.isReal (t:F) j))

set_option maxHeartbeats 900000 in
include mass hc in
theorem mixed_regular_error (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : InfinitePlace F → ℕ), (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      (∀ j, MixedFourierLaw (n j)) → ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) →
      let f := mixedRawTerm E ν τ L n (heckeExponents (S:=S) (K:=K) I)
      Summable f ∧ ‖(∑' t, f t) / (mixedDen E n:ℂ)‖ ≤
        C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  obtain ⟨C,hC,h⟩ := mixed_weighted_sum E ν τ mass hc L bad inv hexc hε
  refine ⟨C,hC,?_⟩
  intro n hn even hf R hR I hl hr cop f
  let r := heckeExponents (S:=S) (K:=R) I
  let g := mixedWeightedTerm E ν τ L n r
  let A := Real.sqrt (absDiscWW F) * zetaWW E
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (disc_bound F)) (zeta_bound E)
  have hd : (mixedDen E n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mixed_den_pos E n hn).ne'
  have he (t : Fˣ) : f t / (mixedDen E n:ℂ) = g t / (A:ℂ) := by
    unfold f g mixedWeightedTerm mixedRawTerm
    rw [mul_div_assoc,mixed_division E n hn even hf t,← mul_div_assoc]
  obtain ⟨hg,hb⟩ := h n hn even hf R hR I hl hr cop
  constructor
  · exact ((hg.div_const (A:ℂ)).mul_right (mixedDen E n:ℂ)).congr
      (fun t => ((eq_div_iff hd).mp (he t).symm))
  rw [← tsum_div_const]
  simp_rw [he]
  rw [tsum_div_const,norm_div,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans ha)]
  exact (div_le_self (norm_nonneg _) ha).trans ((norm_tsum_le_tsum_norm hg.norm).trans hb)

end QuadraticTwists.Hilbert.Hecke
