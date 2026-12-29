import HilbertMixedFlipShell

/-! §23. Translating a vector by a nonzero diagonal element preserves
each integrable torus period. Samples are extended by zero at zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t) {σ : M.P.Ω}

def mixedSample (φ : M.P.X σ →ₗ[ℂ] ℂ) (v : M.P.X σ) (y : K) : ℂ :=
  if hy : y ≠ 0 then φ (M.P.ρ σ (torusAt w M R y hy) v) else 0

theorem mixed_sample_shift (ν : Measure (fieldAt w))
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun y => a*y) ν ν) (φ : M.P.X σ →ₗ[ℂ] ℂ) (v : M.P.X σ)
    (hi : Integrable (mixedSample w M R φ v) ν) (a : K) (ha : a ≠ 0) :
    Integrable (mixedSample w M R φ (M.P.ρ σ (torusAt w M R a ha) v)) ν ∧
    (∫ y, mixedSample w M R φ (M.P.ρ σ (torusAt w M R a ha) v) y ∂ν) =
      ∫ y, mixedSample w M R φ v y ∂ν := by
  have he : mixedSample w M R φ (M.P.ρ σ (torusAt w M R a ha) v) =
      mixedSample w M R φ v ∘ (fun y => a*y) := by
    funext y
    by_cases hy : y ≠ 0
    · have hm : torusAt w M R y hy * torusAt w M R a ha =
          torusAt w M R (a*y) (mul_ne_zero ha hy) := by
        unfold torusAt
        rw [← R.mul]
        apply congrArg R.e
        apply congrArg (projAt w)
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
      rw [Function.comp_apply,mixedSample,mixedSample,dif_pos hy,dif_pos (mul_ne_zero ha hy),
        ← M.P.rep,hm]
    simp [mixedSample,not_ne_iff.mp hy]
  rw [he]
  have hp := inv a ha
  exact ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,
    hp.integral_comp (Homeomorph.mulLeft₀ a ha).measurableEmbedding (mixedSample w M R φ v)⟩

end QuadraticTwists.Hilbert.Hecke
