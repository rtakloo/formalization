import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §24. Integrating a strongly continuous isometric action against
a continuous L¹ function. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped InnerProductSpace
variable {G H : Type} [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure G} {f : G → ℂ} (ρ : G → H ≃ₗᵢ[ℂ] H)
    (hr : ∀ a, Continuous (fun g => ρ g a)) (hc : Continuous f) (hi : Integrable f μ)

include hr hc hi in
theorem orbit_smul_integrable (v : H) : Integrable (fun g => f g • ρ g v) μ := by
  apply (hi.norm.mul_const ‖v‖).mono' (hc.smul (hr v)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by simp [norm_smul]

variable [CompleteSpace H]

def isometricIntegral : H →ₗ[ℂ] H where
  toFun v := ∫ g, f g • ρ g v ∂μ
  map_add' u v := by
    simp only [map_add,smul_add]
    exact integral_add (orbit_smul_integrable ρ hr hc hi u) (orbit_smul_integrable ρ hr hc hi v)
  map_smul' a v := by
    simp only [map_smul,RingHom.id_apply]
    simp_rw [smul_comm _ a,integral_smul]

theorem isometricIntegral_pair (u v : H) :
    ⟪u,isometricIntegral ρ hr hc hi v⟫_ℂ = ∫ g, f g * ⟪u,ρ g v⟫_ℂ ∂μ := by
  have he := integral_inner (𝕜:=ℂ) (orbit_smul_integrable ρ hr hc hi v) u
  simp only [inner_smul_right] at he
  exact he.symm

end QuadraticTwists.Hilbert.Hecke
