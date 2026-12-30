import Manin.RegularProduct
import Manin.Convolution
import Mathlib.MeasureTheory.Integral.Pi

/-! §3, Lemma 3.3. An ordered product of local box operators integrates
over the corresponding finite product of local spaces. -/

namespace Manin

open MeasureTheory
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)] {μ : ∀ i, Measure (Y i)}
    [∀ i, IsFiniteMeasure (μ i)] {u : ∀ i, Y i → W} {χ : ∀ i, Y i → ℂ}
    (hu : ∀ i, Measurable (u i)) (hm : ∀ i, Measurable (χ i)) (hi : ∀ i, Integrable (χ i) (μ i))

include hu hm hi

theorem integrable_finite_box_product (n : ℕ) (F : W →ᵇ ℂ) (t : W) :
    Integrable (fun y : ∀ i : Fin n, Y i =>
      (∏ i : Fin n, χ i (y i)) * F (t - ∑ i : Fin n, u i (y i)))
      (Measure.pi (fun i : Fin n => μ i)) := by
  have hw : Measurable (fun y : ∀ i : Fin n, Y i => ∏ i : Fin n, χ i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  have hs : Measurable (fun y : ∀ i : Fin n, Y i => ∑ i : Fin n, u i (y i)) :=
    Finset.measurable_sum _ fun i _ => (hu i).comp (measurable_pi_apply i)
  have ht : Measurable (fun y : ∀ i : Fin n, Y i => t - ∑ i : Fin n, u i (y i)) :=
    (continuous_const.sub continuous_id).measurable.comp hs
  have hp : Integrable (fun y : ∀ i : Fin n, Y i => ∏ i : Fin n, χ i (y i))
      (Measure.pi (fun i : Fin n => μ i)) := by
    letI : ∀ i : Fin n, MeasureSpace (Y i) := fun i => ⟨μ i⟩
    haveI : ∀ i : Fin n, SigmaFinite (volume : Measure (Y i)) :=
      fun i => inferInstanceAs (SigmaFinite (μ i))
    exact Integrable.fin_nat_prod (E := fun i : Fin n => Y i)
      (f := fun i => χ i) (fun i => hi i)
  refine (hp.norm.mul_const ‖F‖).mono' (hw.mul (F.continuous.measurable.comp ht)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)

theorem regularProduct_boxOperator_eq_integral (n : ℕ) (F : W →ᵇ ℂ) (t : W) :
    regularProduct (fun i => boxOperator (hu i) (hi i)) n F t =
      ∫ y : ∀ i : Fin n, Y i, (∏ i : Fin n, χ i (y i)) * F (t - ∑ i : Fin n, u i (y i))
        ∂Measure.pi (fun i : Fin n => μ i) := by
  induction n generalizing F with
  | zero =>
    simp [regularProduct, measureReal_def]
  | succ n ih =>
    have h := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => μ i) (Fin.last n)).symm
    have hI := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (integrable_finite_box_product hu hm hi (n+1) F t)
    rw [regularProduct, ContinuousLinearMap.comp_apply, ih, ← h.integral_comp']
    simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succAbove _ (Fin.last n), Fin.sum_univ_succAbove _ (Fin.last n),
      Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hI ⊢
    rw [integral_prod_symm _ hI]
    rw [Fin.succAbove_last]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    rw [boxOperator_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_assoc, mul_left_comm, sub_sub, add_comm]
    rfl

end Manin
