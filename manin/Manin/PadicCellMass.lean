import Manin.PadicFibers
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! §6. A normal unit coordinate and the remaining zero-residue
coordinates give the exact raw mass of a first-contact chart. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p d : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    (σ : Measure ℤ_[p]) [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]

theorem padic_units_mass :
    σ.real {x | PadicInt.toZMod x ≠ 0} = ((p : ℝ) - 1) / p := by
  change σ.real ({x | PadicInt.toZMod x = 0}ᶜ) = _
  rw [measureReal_compl (padic_fiber_measurable _), padic_full_fiber_measureReal,
    measureReal_univ_eq_one, sub_div, div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

/-- The formula includes dimension one, where the product is empty. -/
theorem padic_transverse_mass (hd : 1 ≤ d) :
    ((p : ℝ≥0∞)⁻¹ • Measure.pi
      (fun _ : Fin (d - 1) => σ.restrict {x | PadicInt.toZMod x = 0})).real univ =
      1 / (p : ℝ) ^ d := by
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.pi_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, Measure.restrict_apply_univ]
  change (p : ℝ)⁻¹ * (σ.real {x | PadicInt.toZMod x = 0}) ^ (d - 1) = _
  rw [padic_full_fiber_measureReal, measureReal_univ_eq_one, one_div, one_div, ← inv_pow,
    ← pow_succ', Nat.sub_add_cancel hd]

theorem padic_cell_mass {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {ν : Measure A} {μ : Measure D} {U : Set D} {c : A × ℤ_[p] → D}
    (hc : Measurable c)
    (h : μ.restrict U = ((ν.prod σ).restrict {q | PadicInt.toZMod q.2 ≠ 0}).map c)
    (hν : ν.real univ = 1 / (p : ℝ) ^ d) :
    μ.real U = ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) := by
  have he : {q : A × ℤ_[p] | PadicInt.toZMod q.2 ≠ 0} =
      (univ : Set A) ×ˢ {x | PadicInt.toZMod x ≠ 0} := by
    ext x
    simp
  rw [← measureReal_restrict_apply_univ, h, measureReal_def, Measure.map_apply hc .univ,
    preimage_univ, Measure.restrict_apply_univ, he, ← measureReal_def, measureReal_prod_prod,
    hν, padic_units_mass, div_mul_div_comm, one_mul, pow_succ]

end Manin
