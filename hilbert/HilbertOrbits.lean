import HilbertWW

/-! §25. Open Bruhat cell modulo scalars. The two unipotents
translate the normalized diagonal entries independently. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F : Type*} [Field F]

def cell (x y b : F) : Matrix (Fin 2) (Fin 2) F :=
  !![x, x*y-b; 1, y]

def unip (u : F) : Matrix (Fin 2) (Fin 2) F := !![1,u;0,1]

theorem cell_det (x y b : F) : (cell x y b).det = b := by
  simp [cell,det_fin_two]

theorem translate_cell (x y b u v : F) :
    unip u * cell x y b * unip v = cell (x+u) (y+v) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cell,unip,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem cell_normalize (g : Matrix (Fin 2) (Fin 2) F) (h : g 1 0 ≠ 0) :
    (g 1 0)⁻¹ • g = cell (g 0 0/g 1 0) (g 1 1/g 1 0) (g.det/(g 1 0)^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cell,det_fin_two] <;> field_simp; ring

theorem cell_unique {x y b x' y' b' c : F}
    (he : c • cell x y b = cell x' y' b') :
    c = 1 ∧ x = x' ∧ y = y' ∧ b = b' := by
  have hc : c = 1 := by simpa [cell] using congrArg (fun g => g 1 0) he
  rw [hc,one_smul] at he
  exact ⟨hc,by simpa [cell] using congrArg (fun g => g 0 0) he,
    by simpa [cell] using congrArg (fun g => g 1 1) he,
    by simpa only [cell_det] using congrArg Matrix.det he⟩

theorem orbit_iff (x y b x' y' b' : F) :
    (∃ u v c, c ≠ (0:F) ∧ c • (unip u * cell x y b * unip v) = cell x' y' b') ↔ b = b' := by
  constructor
  · rintro ⟨u,v,c,_,h⟩
    rw [translate_cell] at h
    exact (cell_unique h).2.2.2
  · rintro rfl
    exact ⟨x'-x,y'-y,1,one_ne_zero,by simp [translate_cell]⟩

end QuadraticTwists.Hilbert.Hecke
