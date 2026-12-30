import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §6.1. Pointwise representatives for the continuous part of L² on
a compact space with a full-support finite measure. -/

namespace Manin
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (π : Measure X) [IsFiniteMeasure π]

/-- A total choice used only on classes represented by continuous functions. -/
noncomputable def sliceRep : Lp ℂ 2 π → C(X,ℂ) :=
  Function.invFun (ContinuousMap.toLp 2 π ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 π)

theorem sliceRep_toLp [π.IsOpenPosMeasure] (f : C(X,ℂ)) :
    sliceRep π (ContinuousMap.toLp 2 π ℂ f) = f :=
  Function.leftInverse_invFun (ContinuousMap.toLp_injective π) f

theorem norm_sq_toLp_two (f : C(X,ℂ)) :
    ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂π := by
  apply Complex.ofReal_injective
  have he (u : Lp ℂ 2 π) : ⟪u,u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K u
  rw [← he, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) π f (𝕜 := ℂ)] with r hr
  rw [hr, Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem sliceRep_norm_sq [π.IsOpenPosMeasure] {u : Lp ℂ 2 π}
    (hu : u ∈ Set.range (ContinuousMap.toLp 2 π ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 π)) :
    ‖u‖ ^ 2 = ∫ r, ‖sliceRep π u r‖ ^ 2 ∂π := by
  obtain ⟨f,rfl⟩ := hu
  rw [sliceRep_toLp, norm_sq_toLp_two]

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- The sup-norm integral has the prescribed L² class. -/
theorem toLp_average {W : G → Lp ℂ 2 π} {F : G → C(X,ℂ)}
    (hf : Integrable F μ) (he : ∀ g, W g = ContinuousMap.toLp 2 π ℂ (F g)) :
    (∫ g, W g ∂μ) = ContinuousMap.toLp 2 π ℂ (∫ g, F g ∂μ) := by
  rw [funext he]
  exact (ContinuousMap.toLp 2 π ℂ).integral_comp_comm hf

/-- Evaluate on continuous representatives after integration. -/
theorem sliceRep_integral [π.IsOpenPosMeasure] {W : G → Lp ℂ 2 π} {F : G → C(X,ℂ)}
    (hf : Integrable F μ) (he : ∀ g, W g = ContinuousMap.toLp 2 π ℂ (F g)) (x : X) :
    sliceRep π (∫ g, W g ∂μ) x = ∫ g, F g x ∂μ := by
  rw [toLp_average π hf he,sliceRep_toLp,ContinuousMap.integral_apply hf]

end Manin
