import HilbertMixedExceptionalProduct
import HilbertMixedMass

/-! §§24–25. Collect the local different powers and zeta factors
in the translated exceptional integrals for both singular terms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

theorem mixed_exceptional_mass (E : Finset P) (τ : ∀ w : P, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent 𝔇 w))
    (h : ∀ w ∉ E, localExponent 𝔇 w = 0)
    (hD : Ideal.absNorm 𝔇 = (NumberField.discr F).natAbs)
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent 𝔇 w))
    (D : ∀ w hw, MixedFamily w (L w hw)) (weyl : Bool) :
    mixedExceptional E τ L weyl =
      (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * mixedExceptionalSpectral E τ L D weyl := by
  rw [mixed_exceptional_product E τ L hexc D weyl]
  apply congrArg (· * mixedExceptionalSpectral E τ L D weyl)
  have hm := mixed_mass E τ L h hD (fun _ => 1)
  simp only [prod_const_one,mul_one,finiteDelta_norm E τ L h] at hm
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach] at hm
  exact hm

end QuadraticTwists.Hilbert.Hecke
