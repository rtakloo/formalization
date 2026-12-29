import HilbertDiagonalMass
import HilbertAxisDelta

/-! §24. Collect the Jacobians and local zeta factors in either special cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "D" => differentIdeal ℤ (𝓞 F)

theorem mixed_mass (E : Finset P) (τ : ∀ w : P, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent D w))
    (h : ∀ w ∉ E, localExponent D w = 0)
    (hD : Ideal.absNorm D = (NumberField.discr F).natAbs) (B : P → ℂ) :
    (∏ w ∈ E, ((√‖finiteDelta E τ L w‖ : ℝ) : ℂ) *
      (↑((1 - (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)⁻¹) * B w)) =
    (↑(√(absDiscWW F) * zetaWW E) : ℂ) * ∏ w ∈ E, B w := by
  have aux : (∏ w ∈ E, √‖finiteDelta E τ L w‖) = √(absDiscWW F) := by
    rw [← exceptional_norm E h hD]
    simp_rw [finiteDelta_norm E τ L h]
    apply (sq_eq_sq₀ (prod_nonneg fun _ _ => sqrt_nonneg _) (sqrt_nonneg _)).mp
    rw [← prod_pow,sq_sqrt (prod_nonneg fun _ _ => by positivity)]
    exact prod_congr rfl fun _ _ => sq_sqrt (by positivity)
  rw [prod_mul_distrib,prod_mul_distrib,← Complex.ofReal_prod,aux,
    ← Complex.ofReal_prod,Complex.ofReal_mul,mul_assoc]
  rfl

end QuadraticTwists.Hilbert.Hecke
