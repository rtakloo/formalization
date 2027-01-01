import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic

/-! The sign in (13.5), on the real upper triangular group of SL₂ in
the coordinates h = n(u) diag(a,a⁻¹). Right Haar measure is du times an
invariant measure on the torus. Its image under left translation by
diag(c,c⁻¹) carries c⁻². The last row of a matrix is multiplied by c⁻¹,
so a density homogeneous of degree two in that row carries the same
factor c⁻². This is a check at one real place. -/

namespace Manin
open MeasureTheory Matrix

/-- The matrix n(u) diag(a,a⁻¹). -/
def homHaarBorel (u : ℝ) (a : ℝˣ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(a : ℝ), u * (a⁻¹ : ℝˣ); 0, ((a⁻¹ : ℝˣ) : ℝ)]

/-- Multiplication in the coordinates (u,a). -/
theorem hom_haar_borel_mul (u v : ℝ) (a b : ℝˣ) :
    homHaarBorel u a * homHaarBorel v b = homHaarBorel (u + a ^ 2 * v) (a * b) := by
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hb : (b : ℝ) ≠ 0 := b.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [homHaarBorel, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The last row of a product is the last row of g times a⁻¹. -/
theorem hom_haar_borel_row (u : ℝ) (a : ℝˣ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (homHaarBorel u a * g) 1 = ((a⁻¹ : ℝˣ) : ℝ) • g 1 := by
  ext j
  simp [homHaarBorel, Matrix.mul_apply, Fin.sum_univ_two]

theorem hom_haar_units_val : Measurable ((↑) : ℝˣ → ℝ) := comap_measurable _

theorem hom_haar_units_mul : MeasurableMul ℝˣ where
  measurable_const_mul c := by
    rintro _ ⟨S, hS, rfl⟩
    exact hom_haar_units_val.const_mul (c : ℝ) hS
  measurable_mul_const c := by
    rintro _ ⟨S, hS, rfl⟩
    exact hom_haar_units_val.mul_const (c : ℝ) hS

attribute [local instance] hom_haar_units_mul

variable (μ : Measure ℝˣ) [SFinite μ]

/-- The measure du d^×a is right invariant. -/
theorem hom_haar_borel_right [μ.IsMulRightInvariant] (v : ℝ) (b : ℝˣ) :
    ((volume : Measure ℝ).prod μ).map (fun p => (p.1 + (p.2 : ℝ) ^ 2 * v, p.2 * b)) =
      (volume : Measure ℝ).prod μ := by
  have h := ((MeasurePreserving.id μ).skew_product (μc := (volume : Measure ℝ))
    (μd := volume) (g := fun (a : ℝˣ) u => u + (a : ℝ) ^ 2 * v)
    (by
      change Measurable fun p : ℝˣ × ℝ => p.2 + (p.1 : ℝ) ^ 2 * v
      exact measurable_snd.add
        (((hom_haar_units_val.comp measurable_fst).pow_const 2).mul_const v))
    (Filter.Eventually.of_forall fun a => map_add_right_eq_self volume _))
  have h1 := (Measure.measurePreserving_swap (μ := μ) (ν := (volume : Measure ℝ))).comp
    (h.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := μ)))
  have h2 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_mul_right μ b)).comp h1
  exact h2.map_eq

/-- The image of du d^×a under left translation by diag(c,c⁻¹). -/
theorem hom_haar_borel_left [μ.IsMulLeftInvariant] (c : ℝˣ) :
    ((volume : Measure ℝ).prod μ).map (fun p => (0 + (c : ℝ) ^ 2 * p.1, c * p.2)) =
      ENNReal.ofReal ((c : ℝ) ^ 2)⁻¹ • (volume : Measure ℝ).prod μ := by
  have hc : (c : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 c.ne_zero
  have h1 : Measurable fun u : ℝ => 0 + (c : ℝ) ^ 2 * u :=
    (measurable_const_mul _).const_add 0
  have h := Measure.map_prod_map (volume : Measure ℝ) μ h1 (measurable_const_mul c)
  rw [map_mul_left_eq_self] at h
  refine h.symm.trans ?_
  simp only [zero_add]
  rw [Real.map_volume_mul_left hc, abs_of_pos (inv_pos.mpr (by positivity))]
  ext S hS
  rw [Measure.smul_apply, Measure.prod_apply hS, lintegral_smul_measure, Measure.prod_apply hS]

end Manin
