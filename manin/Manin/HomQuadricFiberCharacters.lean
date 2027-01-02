import Manin.HomQuadricOrbitHeightInstance

/-! The two fiber characters at the base point of the explicit quotient `T\SL₂`.

The boundary section of `𝒪(D)` is fixed by the diagonal stabilizer. The row-vector
linearization of `𝒪(-1,0)` has the standard character `t` on its base fiber. These are
statements about the concrete bundles and matrices already used for the quadric height,
not an identification of the abstract Picard group of the compactification. -/

namespace Manin

open Matrix MulOpposite
open scoped RightActions

section Field

variable {k : Type*} [Field k]

/-- The canonical nonzero boundary vector over the base point. -/
def homQfcBoundaryBase : HomOhcDiagonal k := ⟨(homOhcBase k).pt, 1⟩

/-- The diagonal stabilizer acts trivially on the boundary-section fiber. -/
theorem hom_qfc_boundary_character (t : kˣ) :
    op (homQohTorus k t) • (homQfcBoundaryBase : HomOhcDiagonal k) =
      homQfcBoundaryBase := by
  apply HomOhcDiagonal.ext
  · exact (hom_qoh_stabilizer_torus (homQohTorus k t)).2 ⟨t, rfl⟩
  · rfl

/-- On the row-vector fiber of `𝒪(-1,0)`, `diag(t,t⁻¹)` acts by `t`. -/
theorem hom_qfc_line_character (t : kˣ) :
    op (homQohTorus k t) • homOhcBase k = t • homOhcBase k := by
  apply HomOhcLine.ext
  · exact (hom_qoh_stabilizer_torus (homQohTorus k t)).2 ⟨t, rfl⟩
  · funext i
    change (![1, 0] ᵥ* (homQohTorus k t).1) i = ((t : k) • ![1, 0]) i
    fin_cases i <;>
      simp [homQohTorus, vecMul, dotProduct, Fin.sum_univ_two]

/-- Every stabilizing matrix has a unique torus parameter, and its row-vector fiber
action is multiplication by that parameter. -/
theorem hom_qfc_stabilizer_character (g : SpecialLinearGroup (Fin 2) k)
    (hg : (homOhcBase k).pt <• g = (homOhcBase k).pt) :
    ∃! t : kˣ, g = homQohTorus k t ∧ op g • homOhcBase k = t • homOhcBase k := by
  obtain ⟨t, rfl⟩ := (hom_qoh_stabilizer_torus g).1 hg
  refine ⟨t, ⟨rfl, hom_qfc_line_character t⟩, ?_⟩
  intro s hs
  exact hom_qoh_torus_injective hs.1.symm

end Field

end Manin
