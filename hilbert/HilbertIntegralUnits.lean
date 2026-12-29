import HilbertLocalLift
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.FinCases

/-! §24. Integral matrices of unit determinant norm form a subgroup.
Map this subgroup into the quotient before imposing the shell condition. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable (K : Type) [NormedField K] [IsUltrametricDist K]

def integralUnits : Subgroup (LocalMat K)ˣ where
  carrier := {g | (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1}
  one_mem' := by
    refine ⟨?_,by simp⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  mul_mem' := by
    rintro a b ⟨ha,da⟩ ⟨hb,db⟩
    rw [Set.mem_setOf_eq,Units.val_mul,det_mul,norm_mul,da,db,one_mul]
    refine ⟨?_,rfl⟩
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (ha i 0) (norm_nonneg _) (hb 0 j)
    · rw [norm_mul]
      exact mul_le_one₀ (ha i 1) (norm_nonneg _) (hb 1 j)
  inv_mem' := by
    rintro a ⟨ha,da⟩
    rw [Set.mem_setOf_eq,Matrix.coe_units_inv,det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,da,inv_one]
    refine ⟨?_,rfl⟩
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      norm_mul,norm_inv,da,inv_one,one_mul,Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [ha]

def integralPGL : Subgroup (LocalPGL K) := (integralUnits K).map localClass

theorem integral_PGL_iff (g : LocalPGL K) :
    g ∈ integralPGL K ↔ ∃ a : (LocalMat K)ˣ,
      ((∀ i j, ‖a.val i j‖ ≤ 1) ∧ ‖a.val.det‖ = 1) ∧ localClass a = g := Iff.rfl

end QuadraticTwists.Hilbert.Hecke
