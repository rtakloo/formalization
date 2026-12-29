import HilbertMixedLocalBound
import HilbertMixedIdentityIntegral

/-! §25. The Weyl cell is the zero parameter of the translated
open branch. Absolute convergence allows the torus integral first. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal

theorem mixed_weyl_joint (hc : BallConductor (F:=F) w τ d) :
    Integrable (mixedExcluded w L 0) (mixedMeasure w L) ∧
    (∫ p, mixedExcluded w L 0 p ∂mixedMeasure w L) =
      (↑(Real.sqrt (q ^ d)) : ℂ) * ∫ u, L.ψ u *
        (∫ z, mixedOriginal w L (mixedMatrix z (some 0) u) ∂L.P.ν) ∂μ := by
  obtain ⟨_,_,_,h⟩ := mixed_local_bound w L hc
  have hi := (h 0).1
  refine ⟨hi,?_⟩
  unfold mixedMeasure at hi ⊢
  rw [integral_prod_symm _ hi]
  simp_rw [mixedExcluded,integral_const_mul]
  exact mixedOriginal_shift w L (some 0) (Or.inr rfl)

end QuadraticTwists.Hilbert.Hecke
