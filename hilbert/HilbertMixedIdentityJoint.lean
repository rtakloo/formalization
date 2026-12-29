import HilbertMixedIdentityIntegral
import HilbertMixedLocalBound

/-! §25. The translated identity cell in the regular product coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal
local notation "ν" => (differentScale (fun _ => d) w • μ)

def mixedIdentityJoint (p : K × K) : ℂ :=
  τ p.2 * mixedOriginal w L (mixedMatrix p.1 none p.2 * rowScale L.Δ 1)

theorem mixed_identity_joint (hc : BallConductor (F:=F) w τ d) :
    Integrable (mixedIdentityJoint w L) (mixedMeasure w L) ∧
    (∫ p, mixedIdentityJoint w L p ∂mixedMeasure w L) =
      (↑(Real.sqrt (q ^ d)) : ℂ) * (↑((1-q⁻¹)⁻¹) * L.B.f 1) := by
  have hi : Integrable (mixedIdentityJoint w L) (mixedMeasure w L) :=
    (mixed_identity_integrable w L hc).swap
  refine ⟨hi,?_⟩
  unfold mixedMeasure at *
  rw [integral_prod_symm _ hi]
  simp only [mixedIdentityJoint,integral_const_mul]
  exact mixed_identity_value w L hc

end QuadraticTwists.Hilbert.Hecke
