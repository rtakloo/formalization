import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Section 7. In the coordinates of a basis of rational characters,
negative logarithm transports the product of dt/t to lattice measure.
We include the empty basis. -/
namespace Manin
open MeasureTheory Set

noncomputable def torusNormMeasure : Measure ℝ :=
  ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal x⁻¹)).restrict (Ioi 0)

theorem torus_norm_sigma : SigmaFinite torusNormMeasure := by
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal x⁻¹)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  unfold torusNormMeasure
  infer_instance

theorem torus_norm_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    torusNormMeasure (Ioc a b) = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hb := ha.trans_le hab
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc a b) volume := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono fun x hx => (ha.trans_le hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := integral_inv_of_pos ha hb
  rw [intervalIntegral.integral_of_le hab,Real.log_div hb.ne' ha.ne'] at he
  rw [torusNormMeasure,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc a b ⊆ Ioi 0 from fun _ hx => ha.trans hx.1),
    withDensity_apply _ measurableSet_Ioc,← he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (inv_pos.mpr (ha.trans hx.1)).le

theorem torus_neg_log :
    MeasurePreserving (fun t : ℝ => -Real.log t) torusNormMeasure volume := by
  have hm : Measurable (fun t : ℝ => -Real.log t) := Real.measurable_log.neg
  refine ⟨hm,?_⟩
  symm
  apply Measure.ext_of_Ico
  intro a b hab
  let f : ℝ → ℝ := fun t => -Real.log t
  have he : (f ⁻¹' Ico a b) ∩ Ioi 0 = Ioc (Real.exp (-b)) (Real.exp (-a)) := by
    ext x
    change ((a ≤ -Real.log x ∧ -Real.log x < b) ∧ 0 < x) ↔ _
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hx⟩
      exact ⟨(Real.lt_log_iff_exp_lt hx).mp (neg_lt.mp h₂),
        (Real.log_le_iff_le_exp hx).mp (le_neg.mp h₁)⟩
    · intro hx
      have hp := (Real.exp_pos _).trans hx.1
      exact ⟨⟨le_neg.mpr ((Real.log_le_iff_le_exp hp).mpr hx.2),
        neg_lt.mpr ((Real.lt_log_iff_exp_lt hp).mpr hx.1)⟩,hp⟩
  have hcut : torusNormMeasure (f ⁻¹' Ico a b) =
      torusNormMeasure (Ioc (Real.exp (-b)) (Real.exp (-a))) := by
    rw [torusNormMeasure,Measure.restrict_apply (hm measurableSet_Ico),he,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (Real.exp (-b)) (Real.exp (-a)) ⊆ Ioi 0 from
        fun _ hx => (Real.exp_pos _).trans hx.1)]
  rw [Measure.map_apply hm measurableSet_Ico,hcut,
    torus_norm_interval (Real.exp_pos _) (Real.exp_le_exp.mpr (neg_le_neg hab.le)),
    Real.log_exp,Real.log_exp,Real.volume_Ico,neg_sub_neg]

theorem torus_neg_log_pi (ι : Type) [Fintype ι] :
    MeasurePreserving (fun x : ι → ℝ => fun i => -Real.log (x i))
      (Measure.pi (fun _ => torusNormMeasure)) volume := by
  haveI := torus_norm_sigma
  exact measurePreserving_pi (fun _ : ι => torusNormMeasure) (fun _ => volume)
    (f := fun _ t => -Real.log t) (fun _ => torus_neg_log)

end Manin
