import Manin.UnitaryTate
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Lemma 8.1. Multiplication by an Euler product D scales the residue
at one by D(1). The divided difference of D supplies the regular term. -/

namespace Manin

theorem unitary_pole_mul {U : Set ℂ} (ho : IsOpen U) (hu : (1 : ℂ) ∈ U)
    {D Z : ℂ → ℂ} (hd : DifferentiableOn ℂ D U) (hz : DifferentiableOn ℂ Z U) (A : ℂ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      ∀ s : ℂ, s ≠ 1 → D s * (Z s + A / (s - 1)) = G s + (D 1 * A) / (s - 1) := by
  have hδ := (Complex.differentiableOn_dslope (ho.mem_nhds hu)).mpr hd
  refine ⟨fun s => D s * Z s + dslope D 1 s * A,
    (hd.mul hz).add (hδ.mul_const A), fun s hs => ?_⟩
  simp only [dslope_of_ne D hs, slope_def_field, div_eq_mul_inv]
  ring

end Manin
