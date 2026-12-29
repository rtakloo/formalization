import HilbertMixedCellRegular
import HilbertMixedBProduct

/-! §§24–25. The two finite singular terms of the common test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

theorem mixed_finite_main {K : ℝ}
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
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) (weyl : Bool) :
    mixedCellProduct E τ L ν (heckeExponents (S:=mixedPrimeSet E) (K:=K) I)
      (if weyl then some 0 else none) =
      (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * mixedBProduct E τ L weyl *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ) := by
  rw [mixed_cell_special, mixed_prime_product E (originalTests E τ L) ν τ inv mass hc I hl hu cop,
    mixed_exceptional_mass E τ L (mixed_different_support E cover) hD hexc D,
    mixed_b_product E τ L hexc D]

end QuadraticTwists.Hilbert.Hecke
