import Manin.NormalizedCoefficients
import Mathlib.Data.Complex.BigOperators

/-! Proposition 3.1. Artin and Peyre normalizations for a product test. -/

namespace Manin
open IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

/-- Product of the boundary zeta factors at one place in the indexing of Lemma 3.3. -/
noncomputable def boundaryZeta : (↥S ⊕ T) ⊕ ℕ → ℂ :=
  Sum.elim (fun s => ∏ j, exceptionalZeta (F j) s)
    (fun i => ∏ j, (extensionZeta (F j) (V i) : ℂ))

theorem boundaryZeta_arch (t : T) :
    boundaryZeta (S := S) (V := V) F (.inl (.inr t)) = 1 := by
  simp [boundaryZeta, exceptionalZeta]

variable {Ω : Type*} (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    {g : (↥S ⊕ T) → ℂ} {f : ℕ → ℂ} {lU lX raw w : Ω → ℂ}

/-- The raw integral at each place is common to both normalizations. The
local Artin relation suffices, even when a twisted integral vanishes. -/
theorem normalizedFactor_eq_artin
    (hX : ∀ s, lX (e s) = lU (e s) * boundaryZeta (V := V) F s)
    (hraw : ∀ s, Sum.elim g f s = (lU (e s))⁻¹ * raw (e s))
    (hw : ∀ v, w v = (lX v)⁻¹ * raw v) :
    normalizedFactor (V := V) F g f = w ∘ e := by
  funext s
  have hs : normalizedFactor (V := V) F g f s =
      Sum.elim g f s / boundaryZeta (V := V) F s := by cases s <;> rfl
  rw [hs, Function.comp_apply, hw, hX, hraw, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Reindex the unordered product itself, without a nonvanishing assumption. -/
theorem hasProd_artin_factors
    (he : normalizedFactor (V := V) F g f = w ∘ e)
    (h : HasProd (normalizedFactor (V := V) F g f)
      (∏' s, normalizedFactor (V := V) F g f s)) :
    HasProd w (∏' v, w v) := by
  apply e.hasProd_iff.mp
  rw [he] at h
  rw [← e.tprod_eq w]
  exact h

/-- Insert the global scalar into the main term of Lemma 3.3. The free
factor L is the integral of the translated test against Lebesgue measure. -/
theorem artin_main_term {c : ℝ≥0} {ρ : I → ℝ} {p : ℝ}
    (hp : p = (c : ℝ) * ∏ j, ρ j)
    (he : normalizedFactor (V := V) F g f = w ∘ e) (L : ℂ) :
    (c : ℂ) * ((∏ j, (ρ j : ℂ)) * (∏' s, normalizedFactor (V := V) F g f s) * L) =
      (p : ℂ) * (∏' v, w v) * L := by
  rw [hp, Complex.ofReal_mul, Complex.ofReal_prod, he, ← e.tprod_eq w]
  simp only [Function.comp_apply, mul_assoc]

end Manin
