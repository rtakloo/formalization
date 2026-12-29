import HilbertMixedCellValue

/-! §25. Division of the two distinguished terms of the common
geometric series, with the same Hecke exponents in both terms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Oscillation NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
local notation "𝔇" => differentIdeal ℤ (𝓞 F)
local notation "P" => FinitePlace F

theorem mixed_geometric_main {K : ℝ}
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
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j)
    (hf : ∀ j, MixedFourierLaw (n j)) (he : ∀ j, Even (n j+1))
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) :
    let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
    (mixedCellValue E τ L ν n r none + mixedCellValue E τ L ν n r (some 0)) /
      (mixedDen E n:ℂ) =
        mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) *
          (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ) := by
  intro r
  have h (b : Bool) :
      mixedCellValue E τ L ν n r (if b then some 0 else none) =
      (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * mixedBProduct E τ L b *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ) * mixedRealCells n b := by
    rw [mixed_cell_value_special E τ L ν n r hn he b]
    exact congrArg (· * mixedRealCells n b)
      (mixed_finite_main E τ L ν inv mass hc cover hD hexc D I hl hu cop b)
  have h0 := h false
  have h1 := h true
  simp only [Bool.false_eq_true,if_false,if_true] at h0 h1
  rw [h0,h1]
  exact mixed_main_pair E n hn hf he _ _ _

end QuadraticTwists.Hilbert.Hecke
