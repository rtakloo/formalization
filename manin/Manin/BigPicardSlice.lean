import Manin.BigSimplexIndex
import Manin.TorusJacobian

/-! The index in the positive slice is the cokernel cardinality of an
injective map between based integral lattices. The application still needs
to identify the paper's Picard and boundary lattices with these inputs. -/

namespace Manin

open MeasureTheory Set

variable {n : ℕ} {P Q E : Type*} [AddCommGroup P] [AddCommGroup Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (a : Basis (Fin (n+1)) ℤ P) (b : Basis (Fin (n+1)) ℤ Q)
    (ι : P →ₗ[ℤ] Q) (hι : Function.Injective ι)

include hι in
theorem big_picard_measure :
    torusPicardMeasure a b ι =
      ENNReal.ofReal (1 / (Nat.card (Q ⧸ LinearMap.range ι) : ℝ)) •
        (volume : Measure (Fin (n+1) → ℝ)) := by
  have hd : 0 < (Nat.card (Q ⧸ LinearMap.range ι) : ℝ) :=
    Nat.cast_pos.mpr (torus_index_pos a b ι hι)
  rw [torusPicardMeasure,
    torus_matrix_measure _ hd (torus_index_transpose a b ι hι)]
  simp only [one_div]

variable (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {C : Set E} (e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin (n+1) → ℝ))
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

include hι in
theorem big_picard_slice
    (hdt : dt.map e = torusPicardMeasure a b ι)
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ ∀ j, 0 ≤ e t j) :
    (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ =
      1 / ((Nat.card (Q ⧸ LinearMap.range ι) : ℝ) *
        (n.factorial : ℝ) * ∏ j, ℓ j) := by
  exact big_simplex_index ℓ hℓ e dt _ (torus_index_pos a b ι hι)
    (hdt.trans (big_picard_measure a b ι hι)) hC

end Manin
