import Manin.TorusCutoff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Proposition 8.4. The translated integrals are uniformly bounded
continuous linear functionals on tests restricted to a fixed compact
logarithmic window. -/

namespace Manin
open MeasureTheory Filter

variable {Y H L V : Type*} [MeasurableSpace Y]
    [TopologicalSpace H] [CompactSpace H] [TopologicalSpace L]
    [MeasurableSpace (H × L)] [OpensMeasurableSpace (H × L)]
    {ν : Measure Y} {A : Y → H × L} {w : V → Y → ℂ}
    {b : L → ℝ} [CompactSpace ↥(tsupport b)] {M : ℝ}
    (hA : Measurable A) (hw : ∀ t, Measurable (w t)) (hb : Continuous b)
    (hM : ∀ t, Integrable (fun y => ‖b (A y).2‖ * ‖w t y‖) ν ∧
      (∫ y, ‖b (A y).2‖ * ‖w t y‖ ∂ν) ≤ M)

include hA hw hb hM

theorem torus_cutoff_bound (t : V) (f : C(H × ↥(tsupport b),ℂ)) :
    Integrable (fun y => torusCutoff b f (A y) * w t y) ν ∧
      ‖∫ y, torusCutoff b f (A y) * w t y ∂ν‖ ≤ |M| * ‖f‖ := by
  have h := ((torusCutoff_measurable b f hb).comp hA).mul (hw t)
  have hd : ∀ᵐ y ∂ν, ‖torusCutoff b f (A y) * w t y‖ ≤
      (‖b (A y).2‖ * ‖w t y‖) * ‖f‖ := by
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul,mul_comm _ ‖f‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (torusCutoff_norm_le b f (A y)) (norm_nonneg _)
  obtain ⟨hi,hl⟩ := hM t
  refine ⟨(hi.mul_const ‖f‖).mono' h.aestronglyMeasurable hd,
    (norm_integral_le_of_norm_le (hi.mul_const ‖f‖) hd).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) (norm_nonneg _)

theorem torus_cutoff_functional :
    ∃ T : V → (C(H × ↥(tsupport b),ℂ) →L[ℂ] ℂ), (∀ t, ‖T t‖ ≤ |M|) ∧
      ∀ t f, T t f = ∫ y, torusCutoff b f (A y) * w t y ∂ν := by
  have h := torus_cutoff_bound hA hw hb hM
  let U (t : V) : C(H × ↥(tsupport b),ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, torusCutoff b f (A y) * w t y ∂ν
      map_add' := by
        intro f g
        simp only [torusCutoff_add, add_mul]
        exact integral_add (h t f).1 (h t g).1
      map_smul' := by
        intro r f
        simp only [torusCutoff_smul, RingHom.id_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  have hU (t : V) (f : C(H × ↥(tsupport b),ℂ)) : ‖U t f‖ ≤ |M| * ‖f‖ := (h t f).2
  exact ⟨fun t => (U t).mkContinuous |M| (hU t),
    fun t => (U t).mkContinuous_norm_le (abs_nonneg M) (hU t), fun _ _ => rfl⟩

end Manin
