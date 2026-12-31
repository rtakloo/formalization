import Manin.TorusIndex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! §7. The dual of an integral isomorphism preserves coordinate
volume. Restricting the Picard dual to the boundary lattice changes
this normalization by the index in the direction of (torjac). -/

namespace Manin
open MeasureTheory

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem torus_matrix_measure (T : Matrix J J ℝ) {d : ℝ} (hd : 0 < d) (hT : |T.det| = d) :
    volume.map (Matrix.toLin' T) = ENNReal.ofReal d⁻¹ • (volume : Measure (J → ℝ)) := by
  have hn : T.det ≠ 0 := abs_pos.mp (hT.symm ▸ hd)
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, hT]

theorem torus_unimodular_split (T : Matrix (J ⊕ I) (J ⊕ I) ℝ) (hT : |T.det| = 1) :
    (volume : Measure (J ⊕ I → ℝ)).map (fun u =>
      ((fun j => Matrix.toLin' T u (.inl j)),fun i => Matrix.toLin' T u (.inr i))) =
        (volume : Measure (J → ℝ)).prod (volume : Measure (I → ℝ)) := by
  have h := volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)
  change volume.map ((MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)) ∘
    (Matrix.toLin' T)) = _
  rw [← Measure.map_map h.measurable (Matrix.toLin' T).continuous_of_finiteDimensional.measurable,
    torus_matrix_measure T zero_lt_one hT, inv_one, ENNReal.ofReal_one, one_smul]
  exact h.map_eq

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] (a : Basis J ℤ P)
    (b : Basis J ℤ Q) (f : P →ₗ[ℤ] Q)

noncomputable def torusPicardMeasure : Measure (J → ℝ) :=
  volume.map (Matrix.toLin' ((LinearMap.toMatrix a b f).map (fun z => (z : ℝ))).transpose)

theorem torus_picard_volume (hf : Function.Injective f) :
    ENNReal.ofReal (Nat.card (Q ⧸ LinearMap.range f) : ℝ) • torusPicardMeasure a b f = volume := by
  have hd : 0 < (Nat.card (Q ⧸ LinearMap.range f) : ℝ) :=
    Nat.cast_pos.mpr (torus_index_pos a b f hf)
  rw [torusPicardMeasure,torus_matrix_measure _ hd (torus_index_transpose a b f hf),
    smul_smul,← ENNReal.ofReal_mul hd.le,mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one,one_smul]

theorem torus_jacobian (hf : Function.Injective f)
    (T : Matrix (J ⊕ I) (J ⊕ I) ℝ) (hT : |T.det| = 1) :
    (volume : Measure (J ⊕ I → ℝ)).map (fun u =>
      ((fun j => Matrix.toLin' T u (.inl j)),fun i => Matrix.toLin' T u (.inr i))) =
      ENNReal.ofReal (Nat.card (Q ⧸ LinearMap.range f) : ℝ) •
        (torusPicardMeasure a b f).prod (volume : Measure (I → ℝ)) := by
  rw [torus_unimodular_split T hT, ← torus_picard_volume a b f hf]
  ext s hs
  rw [Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs,lintegral_smul_measure]

end Manin
