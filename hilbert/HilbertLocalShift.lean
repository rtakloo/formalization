import HilbertLocalAt
import HilbertExceptionalMatch

/-! §24. The matrix conjugation used by the exceptional Euler factor
is inner conjugation by the class of diag(a,1). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

def deltaShiftRep (a : K) (ha : a ≠ 0) : InvertibleAt w :=
  ⟨diagAt w a,by simp [diagAt,Matrix.det_fin_two,ha]⟩

def shiftAt (a : K) (ha : a ≠ 0) : LocalPGL K :=
  pglAtHomeo w (projAt w (deltaShiftRep w a ha))

theorem shift_inv (a : K) (ha : a ≠ 0) :
    (shiftAt w a ha)⁻¹ = shiftAt w a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [shiftAt,shiftAt,← pglAt_mul,pglAt_lift]
  refine Eq.trans (congrArg localClass ?_) (map_one localClass)
  apply Units.ext
  change diagAt w a * diagAt w a⁻¹ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,ha]

theorem shift_conjugate (a : K) (ha : a ≠ 0) (x : LocalPGL K) :
    (pglAtHomeo w).symm ((shiftAt w a ha)⁻¹ * x * shiftAt w a ha) =
      conjugateAt w a ha ((pglAtHomeo w).symm x) := by
  obtain ⟨m,rfl⟩ := pglAt_surj w x
  rw [shift_inv,shiftAt,shiftAt,← pglAt_mul,← pglAt_mul,
    Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

end QuadraticTwists.Hilbert.Hecke
