import Manin.SliceContraction
import Mathlib.Probability.ConditionalProbability

/-! Proposition 6.1, step 2. A fresh place gives an admissible vector
and the local contraction estimate on all labels. -/

namespace Manin
open MeasureTheory
open scoped Classical

variable {G E J Y D ι : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : Measure G) (R : G →* (E ≃ₗᵢ[ℂ] E)) (v : ι)
    {Ω : Set Y} {S : J → Set G} {π : J → G → Y} {label : Y → Option D}
    {A : Y → E → E} {P : Finset ι → E → Prop} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hout : ∀ y ∉ Ω, A y = id)
    (hformula : ∀ y ∈ Ω, ∀ j g, label (π j g) = label y → ∀ Φ,
      A y Φ = R g⁻¹ (∫ h, R h Φ ∂ProbabilityTheory.cond ν (S j)))
    (hex : ∀ y ∈ Ω, A y ≠ 0 → ∃ j g, g ∈ S j ∧ label (π j g) = label y)
    (hmono : ∀ T : Finset ι, v ∉ T → ∀ w, P T w → P (insert v T) w)
    (hzero : ∀ T : Finset ι, P T 0)
    (hpres : ∀ T : Finset ι, v ∉ T → ∀ w, P T w → ∀ j g, g ∈ S j →
      P (insert v T) (R g⁻¹ (∫ h, R h w ∂ProbabilityTheory.cond ν (S j))))

include hρ hout hformula hex hmono hzero hpres

/-- A contraction on realized slices suffices. Empty labels act by zero
and labels outside Ω act by the identity. -/
theorem slice_action_of_contraction
    (hcontract : ∀ T : Finset ι, v ∉ T → ∀ w, P T w → ∀ j g, g ∈ S j →
      ‖R g⁻¹ (∫ h, R h w ∂ProbabilityTheory.cond ν (S j))‖ ≤ ρ * ‖w‖) :
    ∀ T : Finset ι, v ∉ T → ∀ w, P T w → ∀ y : Y,
      P (insert v T) (A y w) ∧
      (y ∈ Ω → ‖A y w‖ ≤ ρ * ‖w‖) ∧ (y ∉ Ω → ‖A y w‖ ≤ ‖w‖) := by
  intro T hv w hw y
  by_cases hy : y ∈ Ω
  · by_cases hz : A y = 0
    · rw [hz, Pi.zero_apply, norm_zero]
      exact ⟨hzero _, fun _ => mul_nonneg hρ (norm_nonneg _), fun _ => norm_nonneg _⟩
    obtain ⟨j,g,hg,he⟩ := hex y hy hz
    rw [hformula y hy j g he]
    exact ⟨hpres T hv w hw j g hg, fun _ => hcontract T hv w hw j g hg,
      fun hn => (hn hy).elim⟩
  · rw [hout y hy]
    exact ⟨hmono T hv w hw, fun h => (hy h).elim, fun _ => le_rfl⟩

/-- The unshifted squared-norm estimate is needed only on nonempty slices. -/
theorem slice_action_step
    (hsq : ∀ T : Finset ι, v ∉ T → ∀ w, P T w → ∀ j, (S j).Nonempty →
      ‖∫ h, R h w ∂ProbabilityTheory.cond ν (S j)‖ ^ 2 ≤ ‖w‖ ^ 2 * ρ ^ 2) :
    ∀ T : Finset ι, v ∉ T → ∀ w, P T w → ∀ y : Y,
      P (insert v T) (A y w) ∧
      (y ∈ Ω → ‖A y w‖ ≤ ρ * ‖w‖) ∧ (y ∉ Ω → ‖A y w‖ ≤ ‖w‖) := by
  refine slice_action_of_contraction ν R v hρ hout hformula hex hmono hzero hpres ?_
  intro T hv w hw j g hg
  exact slice_norm_of_square R g hρ (hsq T hv w hw j ⟨g,hg⟩)

end Manin
