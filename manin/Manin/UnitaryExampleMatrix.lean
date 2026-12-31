import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Example 9.4. The diagonal and upper triangular matrices preserve
the antidiagonal Hermitian form. Compute the Lie bracket and the
two-step multiplication formula directly in dimension three. -/
namespace Manin

variable {K : Type*} [Field K] (σ : K ≃+* K)

noncomputable def unitaryExampleJ (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![0,0,1;0,1,0;1,0,0]

noncomputable def unitaryExampleDiag (z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![z,0,0;0,σ z / z,0;0,0,(σ z)⁻¹]

noncomputable def unitaryExampleLie (x u : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,x,u;0,0,-σ x;0,0,0]

noncomputable def unitaryExampleExp (x u : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1,x,u-x*σ x/2;0,1,-σ x;0,0,1]

def UnitaryExampleSpecial (A : Matrix (Fin 3) (Fin 3) K) : Prop :=
  A.det = 1 ∧ (A.transpose.map σ) * unitaryExampleJ K * A = unitaryExampleJ K

theorem unitary_example_diag (hs : Function.Involutive σ) {z : K} (hz : z ≠ 0) :
    UnitaryExampleSpecial σ (unitaryExampleDiag σ z) := by
  have hz' : σ z ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hz
  constructor
  · simp [Matrix.det_fin_three,unitaryExampleDiag]
    field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitaryExampleDiag,unitaryExampleJ,Matrix.mul_apply,Fin.sum_univ_succ,hs z,hz,hz']

theorem unitary_example_bracket (x y u v : K) :
    unitaryExampleLie σ x u * unitaryExampleLie σ y v -
    unitaryExampleLie σ y v * unitaryExampleLie σ x u =
    unitaryExampleLie σ 0 (y*σ x-x*σ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryExampleLie,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem unitary_example_bracket_trace (hs : Function.Involutive σ) (x y : K) :
    σ (y*σ x-x*σ y) = -(y*σ x-x*σ y) := by
  rw [map_sub,map_mul,map_mul,hs x,hs y]
  ring

variable [CharZero K]

theorem unitary_example_bracket_range (hs : Function.Involutive σ) (u : K) :
    (∃ x y, y*σ x-x*σ y = u) ↔ σ u = -u := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact unitary_example_bracket_trace σ hs x y
  · intro hu
    refine ⟨1,u/2,?_⟩
    rw [map_one,map_div₀,hu,map_ofNat]
    ring

theorem unitary_example_exp (hs : Function.Involutive σ) (x u : K) (hu : σ u = -u) :
    UnitaryExampleSpecial σ (unitaryExampleExp σ x u) := by
  constructor
  · simp [Matrix.det_fin_three,unitaryExampleExp]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitaryExampleExp,unitaryExampleJ,Matrix.mul_apply,Fin.sum_univ_succ,hs x,hu,map_ofNat]
    ring

theorem unitary_example_bch (x y u v : K) :
    unitaryExampleExp σ x u * unitaryExampleExp σ y v =
    unitaryExampleExp σ (x+y) (u+v+(y*σ x-x*σ y)/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryExampleExp,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

omit [CharZero K] in
theorem unitary_example_adjoint (hs : Function.Involutive σ) {z : K} (hz : z ≠ 0)
    (x u : K) :
    unitaryExampleDiag σ z * unitaryExampleLie σ x u =
      unitaryExampleLie σ (z^2/σ z*x) (z*σ z*u) * unitaryExampleDiag σ z := by
  have hz' : σ z ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryExampleDiag,unitaryExampleLie,Matrix.mul_apply,Fin.sum_univ_succ,hs z]
    <;> field_simp <;> ring

end Manin
