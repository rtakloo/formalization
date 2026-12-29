import HilbertLocalTorus

/-! §24. Plancherel inversion on translates gives pointwise
bi-invariance. Only representations with nonzero multiplier need
supply a fixed vector, and no L² uniqueness argument is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (P : LocalPlancherel)

def localUnitary : Prop :=
  ∀ σ g v u, inner (𝕜:=ℂ) (P.ρ σ g v) (P.ρ σ g u) = inner (𝕜:=ℂ) v u

theorem local_fixed_inverse (σ : P.Ω) (k : P.G) (hk : P.ρ σ k (P.h σ) = P.h σ) :
    P.ρ σ k⁻¹ (P.h σ) = P.h σ := by
  apply (P.ρ σ k).injective
  rw [← P.rep,mul_inv_cancel,rep_one,hk]

theorem local_biinvariant (hu : localUnitary P) (a g b : P.G)
    (ha : ∀ σ, P.A σ ≠ 0 → P.ρ σ a (P.h σ) = P.h σ)
    (hb : ∀ σ, P.A σ ≠ 0 → P.ρ σ b (P.h σ) = P.h σ) :
    P.f (a*g*b) = P.f g := by
  rw [local_inversion,local_inversion]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun σ => ?_
  by_cases hσ : P.A σ = 0
  · simp [hσ]
  dsimp only
  rw [mul_inv_rev,mul_inv_rev,P.rep,P.rep,local_fixed_inverse P σ a (ha σ hσ),
    ← hu σ b,hb σ hσ,← P.rep,mul_inv_cancel,rep_one]

theorem local_level (hu : localUnitary P) (H : Subgroup P.G)
    (hf : ∀ σ, P.A σ ≠ 0 → ∀ k ∈ H, P.ρ σ k (P.h σ) = P.h σ) :
    ∀ a ∈ H, ∀ b ∈ H, ∀ g, P.f (a*g*b) = P.f g :=
  fun a ha b hb g => local_biinvariant P hu a g b (fun σ h => hf σ h a ha)
    (fun σ h => hf σ h b hb)

end QuadraticTwists.Hilbert.Hecke
