import Manin.BumpMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-! Proposition 11.1. Tilting the finite marginals requires integrability
of the local weights. The unweighted local measures need only be sigma finite. -/
namespace Manin
open MeasureTheory Set Filter
open scoped ENNReal

theorem big_map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {p : X → Y} {w : Y → ℝ}
    (hp : Measurable p) (hw : Measurable w) :
    bumpMeasure (μ.map p) w = (bumpMeasure μ (w ∘ p)).map p := by
  ext s hs
  rw [bumpMeasure,withDensity_apply _ hs,setLIntegral_map hs hw.ennreal_ofReal hp,
    Measure.map_apply hp hs,bumpMeasure,withDensity_apply _ (hp hs)]
  rfl

theorem big_pi_integral {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [h : ∀ i, SigmaFinite (μ i)]
    (w : ∀ i, X i → ℝ) (hi : ∀ i, Integrable (w i) (μ i)) :
    Integrable (fun x => ∏ i, w i (x i)) (Measure.pi μ) ∧
      (∫ x, ∏ i, w i (x i) ∂Measure.pi μ) = ∏ i, ∫ x, w i x ∂μ i := by
  letI : ∀ i, MeasureSpace (X i) := fun i => ⟨μ i⟩
  letI : ∀ i, SigmaFinite (volume : Measure (X i)) := h
  exact ⟨Integrable.fintype_prod_dep (f := w) hi,integral_fintype_prod_eq_prod ι w⟩

theorem big_pi_density {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (w : ∀ i, X i → ℝ) (hi : ∀ i, Integrable (w i) (μ i)) (hn : ∀ i x, 0 ≤ w i x) :
    bumpMeasure (Measure.pi μ) (fun x => ∏ i, w i (x i)) =
      Measure.pi (fun i => bumpMeasure (μ i) (w i)) := by
  have hm (i) (s : Set (X i)) (hs : MeasurableSet s) :
      bumpMeasure (μ i) (w i) s = ENNReal.ofReal (∫ x in s, w i x ∂μ i) := by
    rw [bumpMeasure,withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (Eventually.of_forall (hn i))]
  letI : ∀ i, IsFiniteMeasure (bumpMeasure (μ i) (w i)) := fun i =>
    ⟨by rw [hm i univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have h := big_pi_integral (fun i => (μ i).restrict (s i)) w
    (fun i => (hi i).integrableOn)
  rw [bumpMeasure,withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal h.1
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i (x i)),h.2,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  exact Finset.prod_congr rfl fun i _ => (hm i (s i) (hs i)).symm

end Manin
