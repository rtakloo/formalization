import HilbertOrbits
import HilbertGlobalUnfold

/-! §25. Rational T–N double cosets, retaining both diagonal entries
to absorb the projective scalar. -/
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F : Type*} [Field F]

def mixed (t : F) : Matrix (Fin 2) (Fin 2) F := !![-t,-1;1,0]

def rowScale (u v : F) : Matrix (Fin 2) (Fin 2) F := !![u,0;0,v]

theorem mixed_cells (g : Matrix (Fin 2) (Fin 2) F) (hd : g.det ≠ 0) :
    ∃ u v y : F, u ≠ 0 ∧ v ≠ 0 ∧
      (g = rowScale u v * unip y ∨
        ∃ t, g = rowScale u v * mixed t * unip y) := by
  by_cases hc : g 1 0 = 0
  · rw [det_fin_two,hc,mul_zero,sub_zero] at hd
    have ha := left_ne_zero_of_mul hd
    refine ⟨_,_,g 0 1/g 0 0,ha,right_ne_zero_of_mul hd,Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowScale,unip,Matrix.mul_apply,Fin.sum_univ_two,hc,ha]
    field_simp
  · refine ⟨g.det/g 1 0,g 1 0,g 1 1/g 1 0,div_ne_zero hd hc,hc,Or.inr
      ⟨-(g 0 0*g 1 0)/g.det,?_⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowScale,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two,hc] <;>
      field_simp <;> simp [det_fin_two] <;> ring

theorem mixed_unique (u v t y s : F) (h : rowScale u v * mixed t * unip y = mixed s) :
    v = 1 ∧ y = 0 ∧ u = 1 ∧ t = s := by
  have e (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) h
  have hv : v = 1 := by simpa [rowScale,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two] using e 1 0
  subst v
  have hy : y = 0 := by simpa [rowScale,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two] using e 1 1
  subst y
  have hu : u = 1 := by simpa [rowScale,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two] using e 0 1
  subst u
  exact ⟨rfl,rfl,rfl,by simpa [rowScale,mixed,unip,Matrix.mul_apply,Fin.sum_univ_two] using e 0 0⟩

open MeasureTheory Finset

theorem wt_good {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (r : ℕ) (q : ℝ)
    (χ : ℕ → G → ℂ) (hm : ∀ j x y, χ j (x+y) = χ j x * χ j y)
    (hu : μ.real Set.univ = 1) (ht : ∀ x, χ r x = 1)
    (hn : ∀ j < r, ∃ x, χ j x ≠ 1) :
    (↑(q^(-(r:ℝ)/2)):ℂ) * (∑ j ∈ range (r+1), ∫ x, χ j x ∂μ) = ↑(q^(-(r:ℝ)/2)) := by
  rw [sum_range_succ,sum_eq_zero (fun j hj => kill_frequency μ (χ j) (hm j)
    (hn j (mem_range.mp hj)))]
  simp [ht,integral_const,hu]

end QuadraticTwists.Hilbert.Hecke
