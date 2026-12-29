import HilbertMixedSignedUniform
import HilbertMixedScaledLattice

/-! §25. Multiply the real regular estimates relative to the
identity cell, with the full weights as lattice scales. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset Real
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F

omit [IsTotallyReal F] in
def mixedWeights (n : V → ℕ) (j : V) : ℝ := (n j:ℝ)+1

def mixedSignedArch (n : V → ℕ) (t : Fˣ) : ℂ :=
  ∏ j, (mixedArch (n j) (some (arch IsTotallyReal.isReal (t:F) j)) / mixedArch (n j) none)

theorem mixed_signed_product :
    ∃ C : ℝ, 0 < C ∧ ∀ n : V → ℕ, (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      (∀ j, MixedFourierLaw (n j)) → ∀ t : Fˣ,
      ‖mixedSignedArch n t‖ ≤ C * Real.sqrt (∏ j, mixedWeights n j) *
        ∏ j, (1 + |mixedCoords (mixedWeights n) t j|)^(-(2:ℝ)) := by
  obtain ⟨A,hA,h⟩ := mixed_signed_uniform
  refine ⟨A^Fintype.card V,by positivity,?_⟩
  intro n hn he hf t
  have hp (j : V) : 0 < mixedWeights n j := by unfold mixedWeights; positivity
  have hs : Real.sqrt (∏ j, mixedWeights n j) = ∏ j, Real.sqrt (mixedWeights n j) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (prod_nonneg fun j _ => (hp j).le),← prod_pow]
    exact prod_congr rfl fun j _ => (Real.sq_sqrt (hp j).le).symm
  rw [mixedSignedArch,norm_prod,hs,← card_univ,← prod_const,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_le_prod (fun j _ => norm_nonneg _)
  intro j _
  have ht : arch IsTotallyReal.isReal (t:F) j ≠ 0 := (map_ne_zero _).mpr t.ne_zero
  rw [mixedCoords,abs_mul,abs_of_pos (hp j),Real.rpow_neg (add_nonneg zero_le_one (mul_nonneg (hp j).le (abs_nonneg _))),
    Real.rpow_two,← div_eq_mul_inv]
  exact (h (n j) (hn j) (he j) (hf j) _ ht).2

end QuadraticTwists.Hilbert.Hecke
