import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Convert
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! §§26–27, v1 lines 5782–5797 and 6003–6009. Regular terms only.
A product shear followed by a swap gives the multiplicative substitution.
The entry identity works even for a commutative adelic coefficient ring.
For regular classes use t ≠ 0,1 and u = t/(1-t). No convergence of the
sum over t or removal of a central truncation is asserted here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Matrix

variable {G : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G]

def ttChange (G : Type*) [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] : G × G ≃ᵐ G × G where
  toFun p := (p.1⁻¹, p.1 * p.2)
  invFun p := (p.1⁻¹, p.1 * p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.inv.prodMk (measurable_fst.mul measurable_snd)
  measurable_invFun := measurable_fst.inv.prodMk (measurable_fst.mul measurable_snd)

variable (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]

theorem ttChange_preserving : MeasurePreserving (ttChange G) (μ.prod μ) (μ.prod μ) := by
  have h : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  convert h.comp (measurePreserving_mul_prod_inv μ μ) using 1
  funext p
  exact Prod.ext rfl (mul_comm _ _)

variable {R : Type*} [CommRing R]

def ttRegularMatrix (t : R) (p : Rˣ × Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![(p.1 : R) * (p.2 : R), (p.1 : R) * t; (p.2 : R), 1]

theorem ttRegularMatrix_det (t : R) (p : Rˣ × Rˣ) :
    (ttRegularMatrix t p).det = (p.1 : R) * (p.2 : R) * (1 - t) := by
  simp only [ttRegularMatrix, Matrix.det_fin_two_of]
  ring

variable [MeasurableSpace Rˣ] [MeasurableMul₂ Rˣ] [MeasurableInv Rˣ]

def ttBefore (t : R) (p : Rˣ × Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![(p.2 : R), t * (↑(p.1⁻¹) : R); (p.1 : R) * (p.2 : R), 1]

theorem ttRegularMatrix_change (t : R) (p : Rˣ × Rˣ) :
    ttRegularMatrix t (ttChange Rˣ p) = ttBefore t p := by
  change ttRegularMatrix t (p.1⁻¹, p.1 * p.2) = _
  simp only [ttRegularMatrix, ttBefore, Units.val_mul, ← mul_assoc,
    Units.inv_mul, one_mul, mul_comm (↑(p.1⁻¹) : R) t]

variable (ν : Measure Rˣ) [SFinite ν] [ν.IsMulLeftInvariant]

theorem tt_regular_change (t : R) (f : Matrix (Fin 2) (Fin 2) R → ℂ) :
    (Integrable (fun p => f (ttBefore t p)) (ν.prod ν) ↔
      Integrable (fun p => f (ttRegularMatrix t p)) (ν.prod ν)) ∧
    (∫ p, f (ttBefore t p) ∂ν.prod ν) = ∫ p, f (ttRegularMatrix t p) ∂ν.prod ν := by
  have h := ttChange_preserving ν
  let g := fun p => f (ttRegularMatrix t p)
  simpa only [g, Function.comp_def, ttRegularMatrix_change] using
    And.intro (h.integrable_comp_emb (ttChange Rˣ).measurableEmbedding (g := g))
      (h.integral_comp' g)

end QuadraticTwists.Hilbert.Hecke
