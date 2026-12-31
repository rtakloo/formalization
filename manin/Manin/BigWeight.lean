import Manin.BigGain
import Manin.BumpMeasure
import Mathlib.MeasureTheory.Measure.Real

/-! Section 10. On the integral cell and on the critical contacts the
change of density has factor one. Everywhere else it is at most one
for a nonnegative height vector. -/

namespace Manin
open MeasureTheory Filter Set
open scoped ENNReal

variable {J X : Type*} [Fintype J] [Nonempty J] [MeasurableSpace X]
    (ℓ κ : J → ℝ) (μ : Measure X) (u : X → J → ℝ)

noncomputable def bigWeighted : Measure X :=
  bumpMeasure μ (fun x => bigGain ℓ κ (u x))

theorem big_weighted_le (hℓ : ∀ j, 0 < ℓ j) (hu : ∀ x, 0 ≤ u x) :
    bigWeighted ℓ κ μ u ≤ μ := by
  refine (withDensity_mono (g := 1) (Eventually.of_forall fun x => ?_)).trans
    (withDensity_one (μ := μ)).le
  exact ENNReal.ofReal_le_one.mpr (big_gain_le_one ℓ κ hℓ (hu x))

theorem big_weighted_finite [IsFiniteMeasure μ] (hℓ : ∀ j, 0 < ℓ j)
    (hu : ∀ x, 0 ≤ u x) : IsFiniteMeasure (bigWeighted ℓ κ μ u) :=
  ⟨lt_of_le_of_lt (big_weighted_le ℓ κ μ u hℓ hu univ) (measure_lt_top μ univ)⟩

theorem big_weighted_cell {C : Set X} (hc : MeasurableSet C)
    {w : J → ℝ} (hw : ∀ x ∈ C, u x = w) :
    (bigWeighted ℓ κ μ u).real C = bigGain ℓ κ w * μ.real C := by
  have he : bigWeighted ℓ κ μ u C = ENNReal.ofReal (bigGain ℓ κ w) * μ C := by
    rw [bigWeighted,bumpMeasure,withDensity_apply _ hc]
    calc
      _ = ∫⁻ _ in C, ENNReal.ofReal (bigGain ℓ κ w) ∂μ := by
        refine lintegral_congr_ae ((ae_restrict_mem hc).mono fun x hx => ?_)
        simp only [hw x hx]
      _ = _ := by rw [setLIntegral_const]
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (big_gain_pos ℓ κ w).le]
  rfl

theorem big_weighted_height (dg : Measure X) (hu : Measurable u) :
    bigWeighted ℓ κ (bumpMeasure dg (fun x => Real.exp (-(∑ j, κ j * u x j)))) u =
      bumpMeasure dg (fun x => (Real.exp (∑ j, ℓ j * u x j)) ^ (-bigA ℓ κ)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-(∑ j, κ j * u x j)))) := by
    exact (show Continuous (fun z : J → ℝ => Real.exp (-(∑ j, κ j * z j))) by
      fun_prop).measurable.comp hu |>.ennreal_ofReal
  rw [bigWeighted,bumpMeasure,bumpMeasure,bumpMeasure,← withDensity_mul dg (g := fun k => ENNReal.ofReal (bigGain ℓ κ (u k))) hm
    (((continuous_bigGain ℓ κ).measurable.comp hu).ennreal_ofReal)]
  congr 1
  funext x
  simp only [Pi.mul_apply,big_gain_height,ENNReal.ofReal_mul (Real.exp_pos _).le]

end Manin
