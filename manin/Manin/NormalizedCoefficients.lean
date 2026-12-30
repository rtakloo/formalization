import Manin.FieldFactors
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! §3. Combine the grouped good-place masses with all exceptional
places, retaining the factors of value one at infinity. -/

namespace Manin
open Filter Topology IsDedekindDomain
open scoped NumberField
variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)

noncomputable def exceptionalZeta (E : Type) [Field E] [NumberField E] [Algebra K E]
    (s : ↥S ⊕ T) : ℂ :=
  Sum.elim (fun v : ↥S => (extensionZeta E v.val : ℂ)) (fun _ => 1) s

theorem prod_exceptionalZeta_inv (E : Type) [Field E] [NumberField E] [Algebra K E] :
    (∏ s : ↥S ⊕ T, (exceptionalZeta E s)⁻¹) = ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹ := by
  rw [Fintype.prod_sum_type]
  simp [exceptionalZeta]

noncomputable def normalizedFactor (g : (↥S ⊕ T) → ℂ) (f : ℕ → ℂ) :
    (↥S ⊕ T) ⊕ ℕ → ℂ :=
  Sum.elim (fun s => g s / ∏ j, exceptionalZeta (F j) s)
    (fun i => f i / ∏ j, (extensionZeta (F j) (V i) : ℂ))

theorem hasProd_normalizedFactor (g : (↥S ⊕ T) → ℂ) (f : ℕ → ℂ) {b : ℂ}
    (hb : HasProd (fun i => f i * rowCorrection (placeNorm V)
      (fun j => fieldRow (F j) hcov) i) b) :
    HasProd (normalizedFactor (V := V) F g f)
      ((∏ s, g s / ∏ j, exceptionalZeta (F j) s) * b) := by
  apply HasProd.sum
  · exact hasProd_fintype _
  · change HasProd (fun i => f i / ∏ j, (extensionZeta (F j) (V i) : ℂ)) b
    simpa only [rowCorrection_field,div_eq_mul_inv] using hb

theorem normalized_main_term (g : (↥S ⊕ T) → ℂ) (f : ℕ → ℂ) (ρ : I → ℝ)
    {b : ℂ} (hb : HasProd (fun i => f i * rowCorrection (placeNorm V)
      (fun j => fieldRow (F j) hcov) i) b) (L : ℂ) :
    (∏ s, g s) * (b * (∏ j, ((ρ j : ℂ) * ∏ v : S, (extensionZeta (F j) v.val : ℂ)⁻¹)) * L) =
      (∏ j, (ρ j : ℂ)) * (∏' s, normalizedFactor (V := V) F g f s) * L := by
  rw [(hasProd_normalizedFactor F hcov g f hb).tprod_eq]
  apply combine_residue_factors
  intro j
  rw [prod_exceptionalZeta_inv]

end Manin
