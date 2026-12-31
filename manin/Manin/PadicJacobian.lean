import Manin.PadicScale
import Manin.PadicOrder
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 6.2. Derive the inverse p factor in the first-contact chart from
the unscaled product law in the original normal coordinate. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (σ : Measure ℤ_[p]) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]

theorem padic_scale_order_one :
    (((p : ℝ≥0∞)⁻¹ • σ).restrict {w | PadicInt.toZMod w ≠ 0}).map
        (fun w : ℤ_[p] => p * w) = σ.restrict (padicOrderOne p) := by
  rw [← padicOrderOne_preimage, ← Measure.restrict_map (padic_scale_embedding p).measurable
    (padicOrderOne_measurable p), padic_scale_zero_fiber, padicOrderOne_restrict]

variable {Y D : Type*} [MeasurableSpace Y] [MeasurableSpace D]
    (ν : Measure Y) [IsFiniteMeasure ν]

theorem padic_scale_product :
    ((((p : ℝ≥0∞)⁻¹ • ν).prod σ).restrict {q | PadicInt.toZMod q.2 ≠ 0}).map
        (Prod.map id (fun w : ℤ_[p] => p * w)) =
      ν.prod (σ.restrict (padicOrderOne p)) := by
  haveI : IsFiniteMeasure ((p : ℝ≥0∞)⁻¹ • ν) :=
    by
      apply Measure.smul_finite
      exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have he : {q : Y × ℤ_[p] | PadicInt.toZMod q.2 ≠ 0} =
      (univ : Set Y) ×ˢ {w | PadicInt.toZMod w ≠ 0} := by ext q; simp
  have hs : ((p : ℝ≥0∞)⁻¹ • ν).prod σ = ν.prod ((p : ℝ≥0∞)⁻¹ • σ) := by
    apply Measure.prod_eq
    intro s t _ _
    rw [Measure.prod_prod, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [mul_assoc, mul_left_comm]
  rw [hs, he, ← Measure.prod_restrict, Measure.restrict_univ, ← Measure.map_prod_map
    _ _ measurable_id (padic_scale_embedding p).measurable, Measure.map_id, padic_scale_order_one]

theorem padic_scale_law {μ : Measure D} {U : Set D} {c : Y × ℤ_[p] → D}
    (hc : Measurable c) (h : (ν.prod (σ.restrict (padicOrderOne p))).map c = μ.restrict U) :
    ((((p : ℝ≥0∞)⁻¹ • ν).prod σ).restrict {q | PadicInt.toZMod q.2 ≠ 0}).map
      (c ∘ Prod.map id (fun w : ℤ_[p] => p * w)) = μ.restrict U := by
  rw [← Measure.map_map hc (measurable_id.prodMap (padic_scale_embedding p).measurable),
    padic_scale_product, h]

end Manin
