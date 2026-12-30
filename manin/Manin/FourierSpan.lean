import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Proposition 6.1, step 1. A continuous family of vectors gives a
bounded linear map of weights. Approximation of the weights therefore
gives approximation in the norm of the target space. -/

namespace Manin
open MeasureTheory Filter

variable {H E : Type*} [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : Measure H) [IsFiniteMeasureOnCompacts σ]
    {Φ : H → E} (hΦ : Continuous Φ)

include hΦ in
theorem integrable_fourier_integrand (f : C(H,ℂ)) :
    Integrable (fun h => f h • Φ h) σ :=
  (f.continuous.smul hΦ).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

include hΦ in
theorem norm_fourier_integral_le (f : C(H,ℂ)) :
    ‖∫ h, f h • Φ h ∂σ‖ ≤ (∫ h, ‖Φ h‖ ∂σ) * ‖f‖ := by
  have hi : Integrable Φ σ := hΦ.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const ‖f‖) (Eventually.of_forall fun h => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm h) (norm_nonneg _)

/-- For E = C(X,ℂ), the target norm controls all evaluation points at once. -/
noncomputable def fourierIntegral : C(H,ℂ) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ h, f h • Φ h ∂σ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_fourier_integrand σ hΦ f)
          (integrable_fourier_integrand σ hΦ g)
      map_smul' := by
        intro c f
        change (∫ h, (c * f h) • Φ h ∂σ) = c • ∫ h, f h • Φ h ∂σ
        simp only [mul_smul, integral_smul] }
    (∫ h, ‖Φ h‖ ∂σ) (norm_fourier_integral_le σ hΦ)

theorem fourierIntegral_apply (f : C(H,ℂ)) :
    fourierIntegral σ hΦ f = ∫ h, f h • Φ h ∂σ := rfl

variable {S : Set C(H,ℂ)} {M : Submodule ℂ E}

include hΦ

theorem fourierIntegral_mem_closure
    (hS : ∀ f ∈ S, (∫ h, f h • Φ h ∂σ) ∈ M)
    {f : C(H,ℂ)} (hf : f ∈ closure (Submodule.span ℂ S : Set C(H,ℂ))) :
    (∫ h, f h • Φ h ∂σ) ∈ closure (M : Set E) := by
  let L := fourierIntegral σ hΦ
  have hle : Submodule.span ℂ S ≤ M.comap L.toLinearMap :=
    Submodule.span_le.mpr fun f hf => hS f hf
  have hmap : Set.MapsTo L (Submodule.span ℂ S : Set C(H,ℂ)) (M : Set E) :=
    fun _ hf => hle hf
  exact hmap.closure L.continuous hf

theorem fourierIntegral_of_dense_span
    (hd : closure (Submodule.span ℂ S : Set C(H,ℂ)) = Set.univ)
    (hS : ∀ f ∈ S, (∫ h, f h • Φ h ∂σ) ∈ M) (f : C(H,ℂ)) :
    (∫ h, f h • Φ h ∂σ) ∈ closure (M : Set E) :=
  fourierIntegral_mem_closure σ hΦ hS (by rw [hd]; exact Set.mem_univ _)

end Manin
