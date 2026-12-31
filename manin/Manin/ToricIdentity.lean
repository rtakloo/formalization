import Manin.TorusPartial

/-! Corollary 8.5. On the trivial unipotent group identify the full
partial-sum statement with the rational height data, including all
integrability and summability conclusions. -/

namespace Manin

open MeasureTheory Filter

variable {K V W A : Type*} [Group K] {Γ : Subgroup K}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace A] [MeasurableSpace V] {D : CountingData Γ A V}
    {u : K × Unit → W} {ξ : K × Unit → A} {φ : A → ℂ} {ψ : V → ℂ}
    {S : Set A} {ω : Measure A} {β : ℕ} {dt : Measure V} {l : Filter V}

theorem toric_identity (pr : W →L[ℝ] V) (κ : W →L[ℝ] ℝ)
    (hu : ∀ γ : Γ, pr (u ((γ : K), ())) = D.multiheight γ)
    (hξ : ∀ γ : Γ, ξ ((γ : K), ()) = D.adelic γ)
    (hw : ∀ γ : Γ, Real.exp (-κ (u ((γ : K), ()))) = (D.height γ)⁻¹)
    (hω : D.omega = ω.restrict S) (hβ : D.beta = (β : ℝ))
    (h : TorusPartial Γ (Measure.dirac ())
      (torusOriginal (fun z => Real.exp (-κ (u (torusBase z))))
        ((pr ∘ u) ∘ torusBase) (ξ ∘ torusBase) φ ψ) l
      ((β : ℂ) * (∫ x in S, φ x ∂ω) * ∫ v, ψ v ∂dt)) :
    TorusPartial Γ (Measure.dirac ())
      (fun t z => (((D.height z.1)⁻¹ : ℝ) : ℂ) * (φ (D.adelic z.1) * ψ (D.multiheight z.1 - t)))
      l ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * ∫ v, ψ v ∂dt) := by
  have he : torusOriginal (fun z : Γ × Unit => Real.exp (-κ (u (torusBase z))))
      ((pr ∘ u) ∘ torusBase) (ξ ∘ torusBase) φ ψ =
      (fun t (z : Γ × Unit) => (((D.height z.1)⁻¹ : ℝ) : ℂ) *
        (φ (D.adelic z.1) * ψ (D.multiheight z.1 - t))) := by
    funext t z
    rcases z with ⟨γ, ⟨⟩⟩
    simp only [torusOriginal, torusBase, Function.comp_apply, hu γ, hξ γ, hw γ]
  rw [he] at h
  rw [hω, hβ, Complex.ofReal_natCast]
  exact h

end Manin
