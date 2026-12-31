import Mathlib.Tactic.LinearCombination
import Manin.UnitaryExampleMatrix

/-! Example 9.4. The trace-zero coordinate is recovered uniquely
from any upper unitriangular matrix preserving the Hermitian form.
Conjugation agrees with the two weights in exponential coordinates. -/

namespace Manin

variable {K : Type*} [Field K] [CharZero K] (σ : K ≃+* K)

theorem unitary_example_coordinates (hs : Function.Involutive σ) (x r t : K) :
    UnitaryExampleSpecial σ !![1,x,r;0,1,t;0,0,1] ↔
    ∃! u, σ u = -u ∧ !![1,x,r;0,1,t;0,0,1] = unitaryExampleExp σ x u := by
  constructor
  · rintro ⟨_,h⟩
    have ht := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 1 2) h
    simp [Matrix.mul_apply,unitaryExampleJ,Fin.sum_univ_succ] at ht
    have ht' : t = -σ x := by linear_combination ht
    subst t
    have hr := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 2 2) h
    simp [Matrix.mul_apply,unitaryExampleJ,Fin.sum_univ_succ,hs x] at hr
    refine ⟨r+x*σ x/2, ⟨?_,?_⟩,?_⟩
    · rw [map_add,map_div₀,map_mul,hs x,map_ofNat]
      linear_combination hr
    · simp only [unitaryExampleExp,add_sub_cancel_right]
    · rintro v ⟨_,hv⟩
      have hv' := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 0 2) hv
      change r = v-x*σ x/2 at hv'
      rw [hv',sub_add_cancel]
  · rintro ⟨u,⟨hu,he⟩,_⟩
    rw [he]
    exact unitary_example_exp σ hs x u hu

theorem unitary_example_exp_conjugate (hs : Function.Involutive σ) {z : K} (hz : z ≠ 0)
    (x u : K) :
    unitaryExampleDiag σ z * unitaryExampleExp σ x u =
      unitaryExampleExp σ (z^2/σ z*x) (z*σ z*u) * unitaryExampleDiag σ z := by
  have hz' : σ z ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryExampleDiag,unitaryExampleExp,Matrix.mul_apply,Fin.sum_univ_succ,hs z]
    <;> field_simp <;> ring

theorem unitary_example_exp_inverse (x u : K) :
    unitaryExampleExp σ x u * unitaryExampleExp σ (-x) (-u) = 1 := by
  rw [unitary_example_bch]
  have hz : -x*σ x-x*σ (-x) = 0 := by rw [map_neg]; ring
  rw [hz,add_neg_cancel,add_neg_cancel,zero_div,add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitaryExampleExp,Matrix.one_apply]

theorem unitary_example_exp_commutator (x y u v : K) :
    unitaryExampleExp σ x u * unitaryExampleExp σ y v *
      unitaryExampleExp σ (-x) (-u) * unitaryExampleExp σ (-y) (-v) =
    unitaryExampleExp σ 0 (y*σ x-x*σ y) := by
  simp only [unitary_example_bch,map_add,map_neg]
  ring

end Manin
