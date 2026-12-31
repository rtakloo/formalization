import Manin.TorusPr
import Manin.TorusJacobian
import Mathlib.LinearAlgebra.Basis.Prod

/-! §7. Apply the Jacobian to the dual of the integral splitting.
Use a basis of the boundary lattice in Picard space followed by a
basis of the invariant characters. -/
namespace Manin

open MeasureTheory

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {P M N Q : Type*} [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]

noncomputable def torusDualMatrix (a : Basis J ℤ P) (b : Basis J ℤ N) (f : P →ₗ[ℤ] N) :=
  ((LinearMap.toMatrix a b f).map (fun z => (z : ℝ))).transpose

theorem torus_dual_matrix_apply (a : Basis J ℤ P) (b : Basis J ℤ N) (f : P →ₗ[ℤ] N)
    (φ : N →+ ℝ) (i : J) :
    Matrix.toLin' (torusDualMatrix a b f) (fun j => φ (b j)) i = φ (f (a i)) := by
  rw [← b.sum_repr (f (a i)),map_sum, Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, torusDualMatrix, Matrix.transpose_apply,
    Matrix.map_apply, LinearMap.toMatrix_apply]

theorem torus_dual_unimodular (a : Basis J ℤ P) (b : Basis J ℤ N) (e : P ≃ₗ[ℤ] N) :
    |(torusDualMatrix a b e.toLinearMap).det| = 1 := by
  have hs : Subsingleton (N ⧸ LinearMap.range e.toLinearMap) :=
    Submodule.subsingleton_quotient_iff_eq_top.mpr (LinearMap.range_eq_top.mpr e.surjective)
  rw [torusDualMatrix,torus_index_transpose a b e.toLinearMap e.injective,
    Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩,Nat.cast_one]

variable (a : Basis J ℤ P) (d : Basis I ℤ M) (b : Basis (J ⊕ I) ℤ N)
    (f : M →+ N) (g : N →+ P) (s : P →+ N)
    (h : Function.Exact f g) (hf : Function.Injective f) (hs : ∀ p, g (s p) = p)

noncomputable def torusCoordinateSplit (u : J ⊕ I → ℝ) : (J → ℝ) × (I → ℝ) :=
  let T := torusDualMatrix (a.prod d) b (torusPrCoords f g s h hf hs).toIntLinearEquiv.toLinearMap
  ((fun j => Matrix.toLin' T u (.inl j)), fun i => Matrix.toLin' T u (.inr i))

theorem torus_coordinate_split (φ : N →+ ℝ) :
    torusCoordinateSplit a d b f g s h hf hs (fun j => φ (b j)) =
      ((fun j => (torusPr ℝ f g s h hf hs φ).1 (a j)),
       (fun i => (torusPr ℝ f g s h hf hs φ).2 (d i))) := by
  apply Prod.ext
  · funext j
    simp only [torusCoordinateSplit, torus_dual_matrix_apply, torusPr_fst]
    change φ (s ((a.prod d) (.inl j)).1 + f ((a.prod d) (.inl j)).2) = φ (s (a j))
    rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, map_zero, add_zero]
  · funext i
    simp only [torusCoordinateSplit, torus_dual_matrix_apply, torusPr_snd]
    change φ (s ((a.prod d) (.inr i)).1 + f ((a.prod d) (.inr i)).2) = φ (f (d i))
    rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, map_zero, zero_add]

theorem torus_coordinate_jacobian (c : Basis J ℤ Q) (ι : P →ₗ[ℤ] Q) (hi : Function.Injective ι) :
    volume.map (torusCoordinateSplit a d b f g s h hf hs) =
      ENNReal.ofReal (Nat.card (Q ⧸ LinearMap.range ι) : ℝ) •
        (torusPicardMeasure a c ι).prod (volume : Measure (I → ℝ)) :=
  torus_jacobian a c ι hi _ (torus_dual_unimodular (a.prod d) b
    (torusPrCoords f g s h hf hs).toIntLinearEquiv)

end Manin
