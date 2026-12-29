import HilbertMixedIndex

/-! §25, v1 lines 5673–5704. Matrices for the mixed orbits.
The scalar from the Weyl translation is retained in the matrix
identity, before passage to the projective group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F : Type} [Field F]

def mixedMatrix (z : F) (δ : Option F) (b : F) : Matrix (Fin 2) (Fin 2) F :=
  rowScale z⁻¹ 1 * mixedCell δ * unip b

theorem mixedMatrix_none (z b : F) :
    mixedMatrix z none b = !![z⁻¹,b/z;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedMatrix,rowScale,mixedCell,unip,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,mul_comm]

theorem mixedMatrix_regular (z t b : F) :
    mixedMatrix z (some t) b = !![-t/z,-(b*t+1)/z;1,b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedMatrix,rowScale,mixedCell,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv] <;>
    ring

theorem mixedMatrix_det (z : F) (δ : Option F) (b : F) :
    (mixedMatrix z δ b).det = z⁻¹ := by
  cases δ <;> simp [mixedMatrix_none,mixedMatrix_regular,det_fin_two,div_eq_mul_inv]
  ring

theorem mixedMatrix_invertible (z : F) (δ : Option F) (b : F) (hz : z ≠ 0) :
    (mixedMatrix z δ b).det ≠ 0 := by
  rw [mixedMatrix_det]
  exact inv_ne_zero hz

theorem mixedShift_identity (z D u : F) :
    mixedMatrix z none (D*u) * rowScale D 1 = mixedMatrix (z/D) none u := by
  rw [mixedMatrix_none,mixedMatrix_none]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowScale,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

theorem mixedShift_open (z D t u : F) (hD : D ≠ 0) :
    mixedMatrix z (some t) (D*u) * rowScale D 1 =
      D • mixedMatrix (z*D) (some (D*t)) u := by
  have h (a : F) : D * (a / (z*D)) = a / z := by
    rw [← div_div, mul_div_cancel₀ _ hD]
  rw [mixedMatrix_regular,mixedMatrix_regular]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowScale,Matrix.mul_apply,Fin.sum_univ_two,h] <;> ring

theorem mixedShift_weyl (z D u : F) (hD : D ≠ 0) :
    mixedMatrix z (some 0) (D*u) * rowScale D 1 =
      D • mixedMatrix (z*D) (some 0) u := by
  simpa only [mul_zero] using mixedShift_open z D 0 u hD

theorem mixedMatrix_weyl_left (z b : F) (hz : z ≠ 0) :
    mixedMatrix z (some 0) b = z⁻¹ • (mixed 0 * mixedMatrix z⁻¹ none b) := by
  rw [mixedMatrix_regular,mixedMatrix_none]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixed,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,hz]
  rw [mul_left_comm,inv_mul_cancel₀ hz,mul_one]

end QuadraticTwists.Hilbert.Hecke
