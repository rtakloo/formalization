import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! §26, v1 lines 5782–5791. Regular torus double orbits over the field.
The coordinates are (t,z,a,b), with z central and the left and right
diagonals normalized at their lower-right entries. In §27 a = 1/x, b = xy.
No singular orbit classification or quotient integration is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F : Type*} [Field F]

def ttCoordinates (M : Matrix (Fin 2) (Fin 2) F) : F × F × F × F :=
  (M 0 1 * M 1 0 / (M 0 0 * M 1 1), M 1 1, M 0 0 / M 1 0, M 1 0 / M 1 1)

def ttFactor (p : F × F × F × F) : Matrix (Fin 2) (Fin 2) F :=
  !![p.2.1,0;0,p.2.1] * !![p.2.2.1,0;0,1] *
    !![1,p.1;1,1] * !![p.2.2.2,0;0,1]

def ttAdmissible (p : F × F × F × F) : Prop :=
  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0

theorem ttFactor_entries (t z a b : F) :
    ttFactor (t,z,a,b) = !![z*a*b,z*a*t;z*b,z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ttFactor, Matrix.mul_apply, Fin.sum_univ_two]

theorem ttCoordinates_factor (p : F × F × F × F) (hp : ttAdmissible p) :
    ttCoordinates (ttFactor p) = p := by
  rcases p with ⟨t,z,a,b⟩
  obtain ⟨_,_,hz,ha,hb⟩ := hp
  change z ≠ 0 at hz
  change a ≠ 0 at ha
  change b ≠ 0 at hb
  rw [ttFactor_entries]
  simp [ttCoordinates]
  constructor <;> field_simp <;> ring

theorem tt_regular_class (M : Matrix (Fin 2) (Fin 2) F)
    (h : ∀ i j, M i j ≠ 0) (hd : M.det ≠ 0) :
    ttAdmissible (ttCoordinates M) ∧ ttFactor (ttCoordinates M) = M ∧
      ∀ p, ttAdmissible p → ttFactor p = M → p = ttCoordinates M := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h11 := h 1 1
  refine ⟨⟨div_ne_zero (mul_ne_zero (h 0 1) h10) (mul_ne_zero h00 h11), ?_,
    h11, div_ne_zero h00 h10, div_ne_zero h10 h11⟩, ?_, ?_⟩
  · intro he
    apply hd
    rw [Matrix.det_fin_two, sub_eq_zero]
    exact ((div_eq_one_iff_eq (mul_ne_zero h00 h11)).mp he).symm
  · unfold ttCoordinates
    rw [ttFactor_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    ring
  · intro p hp he
    rw [← he, ttCoordinates_factor p hp]

end QuadraticTwists.Hilbert.Hecke
