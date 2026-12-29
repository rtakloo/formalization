import HilbertMixedShift
import HilbertEulerScalar

/-! §25. Weyl symmetry on the actual good-place test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

theorem mixed_compact (M : Matrix (Fin 2) (Fin 2) K) (r : ℕ) :
    integralMatrix w (mixed 0 * M) r ↔ integralMatrix w M r := by
  have hd : (mixed (0:K)).det = 1 := by simp [mixed,det_fin_two]
  unfold integralMatrix
  rw [det_mul,hd,one_mul]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  constructor <;> intro h i j <;> fin_cases i
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h 1 j
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h 0 j
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h 1 j
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h 0 j

theorem mixed_weyl_good (z b : K) (hz : z ≠ 0) (r : ℕ) :
    sphericalMatrix w r (mixedMatrix z (some 0) b) =
      sphericalMatrix w r (mixedMatrix z⁻¹ none b) := by
  rw [mixedMatrix_weyl_left z b hz]
  simp only [sphericalMatrix,integral_scale w _ _ (inv_ne_zero hz),mixed_compact]

end QuadraticTwists.Hilbert.Hecke
