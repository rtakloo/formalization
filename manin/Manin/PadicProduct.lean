import Manin.PadicShift
import Manin.PadicFibers
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 6.3. Translation and uniform residues with auxiliary chart coordinates. -/

namespace Manin

open MeasureTheory Set

variable {p m : ℕ} [Fact p.Prime] {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    (ν : Measure Y) (μ : Measure ℤ_[p]) [μ.IsAddLeftInvariant]

/-- Translation of the last digit in the normal coordinate preserves
the product measure on each residue fiber. -/
theorem padic_prod_shift_preserving [SFinite ν] [SFinite μ] (hm : 1 < m) (b : ZMod p) :
    MeasurePreserving (fun q : Y × ℤ_[p] => (q.1, q.2 + (p : ℤ_[p]) ^ (m - 1)))
      ((ν.prod μ).restrict {q | PadicInt.toZMod q.2 = b})
      ((ν.prod μ).restrict {q | PadicInt.toZMod q.2 = b}) := by
  have he : {q : Y × ℤ_[p] | PadicInt.toZMod q.2 = b} =
      (univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = b} := by
    ext q
    simp only [mem_prod, mem_univ, true_and, mem_setOf_eq]
  rw [he, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (MeasurePreserving.id ν).prod (padic_shift_preserving μ hm b)

/-- Each nonzero normal residue receives the same fraction of the mass,
with no normalization of the auxiliary measure. -/
theorem padic_prod_unit_fiber_measureReal [OpensMeasurableSpace ℤ_[p]] [SFinite μ]
    (t : (ZMod p)ˣ) :
    (ν.prod μ).real {q | PadicInt.toZMod q.2 = (t : ZMod p)} =
      (ν.prod μ).real {q | PadicInt.toZMod q.2 ≠ 0} / Fintype.card (ZMod p)ˣ := by
  have hf : {q : Y × ℤ_[p] | PadicInt.toZMod q.2 = (t : ZMod p)} =
      (univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = (t : ZMod p)} := by
    ext q
    simp only [mem_prod, mem_univ, true_and, mem_setOf_eq]
  have hu : {q : Y × ℤ_[p] | PadicInt.toZMod q.2 ≠ 0} =
      (univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x ≠ 0} := by
    ext q
    simp only [mem_prod, mem_univ, true_and, mem_setOf_eq]
  rw [hf, hu, measureReal_prod_prod, measureReal_prod_prod,
    padic_unit_fiber_measureReal μ t, mul_div_assoc]

end Manin
