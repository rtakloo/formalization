import Manin.SliceTranslate
import Manin.SliceRepresentative

/-! §6.1. Realize the translated slice operator pointwise at a
sampling point by using the continuous representative of its L² class. -/

namespace Manin
open MeasureTheory ProbabilityTheory

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (π : Measure X) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    [Group G] [MeasurableSpace G] (R : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    {u : Lp ℂ 2 π} {g : G} {S : Set G} {μ : Measure G} {d : G → X}

theorem translated_slice_eval {F : G → C(X,ℂ)} (hf : Integrable F (cond μ S))
    (he : ∀ t, R (g⁻¹*t) u = ContinuousMap.toLp 2 π ℂ (F t))
    (hd : ∀ t, F t (d g) = sliceRep π u (d t)) :
    let w := R g⁻¹ (∫ t, R t u ∂cond μ S)
    w ∈ Set.range (ContinuousMap.toLp 2 π ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 π) ∧
      sliceRep π w (d g) = (μ.real S)⁻¹ • ∫ t in S, sliceRep π u (d t) ∂μ := by
  dsimp only
  rw [translated_orbit_average]
  refine ⟨⟨_, (toLp_average π hf he).symm⟩,?_⟩
  rw [sliceRep_integral π hf he,integral_cond_slice]
  simp_rw [hd]

end Manin
