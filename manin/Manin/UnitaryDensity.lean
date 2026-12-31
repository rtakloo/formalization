import Manin.UnitaryScaling
import Manin.UnitaryRect
import Manin.UnitaryBox
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A22. Archimedean multiplicative measures with the chosen box normalization. -/

namespace Manin

open MeasureTheory MeasureTheory.Measure Topology
open scoped Classical Real ENNReal

noncomputable def unitaryLift {E : Type} [Field E] (x : E) : Eˣ :=
  if h : x = 0 then 1 else Units.mk0 x h

theorem unitaryLift_val {E : Type} [Field E] (x : Eˣ) :
    unitaryLift x.val = x := by
  apply Units.ext
  simp [unitaryLift, x.ne_zero]

theorem unitaryLift_ne {E : Type} [Field E] {x : E} (hx : x ≠ 0) :
    (unitaryLift x).val = x := by simp [unitaryLift, hx]

section Density

variable {E : Type} [NormedField E] [MeasurableSpace E] [BorelSpace E]

private theorem borel_units (E : Type) [NormedField E] [MeasurableSpace E] [BorelSpace E] :
    BorelSpace Eˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : Eˣ → E) _ = _
  rw [(BorelSpace.measurable_eq (α := E)), ← borel_comap, Units.isEmbedding_val₀.eq_induced]

attribute [local instance] borel_units

private theorem emb_val : MeasurableEmbedding (Units.val : Eˣ → E) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding

theorem unitaryLift_measurable : Measurable (unitaryLift : E → Eˣ) := by
  have h : Measurable (fun x : E => (unitaryLift x).val) := by
    have he : (fun x : E => (unitaryLift x).val) = fun x => if x = 0 then 1 else x := by
      funext x
      by_cases hx : x = 0 <;> simp [unitaryLift, hx]
    rw [he]
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_id
  rintro s ⟨t, ht, rfl⟩
  exact h ht

private noncomputable def fromDensity (μ : Measure E) (d : E → ℝ) : Measure Eˣ :=
  (μ.withDensity (fun x => ENNReal.ofReal (d x))).map unitaryLift

variable (μ : Measure E) [NoAtoms μ] (d : E → ℝ)

/-- The fallback at zero does not alter the measure. The weighted measure
is absolutely continuous with respect to the atomless additive measure. -/
private theorem density_map :
    (fromDensity μ d).map Units.val = μ.withDensity (fun x => ENNReal.ofReal (d x)) := by
  rw [fromDensity, map_map emb_val.measurable unitaryLift_measurable]
  refine (map_congr ?_).trans map_id
  apply (withDensity_absolutelyContinuous μ _).ae_le
  filter_upwards [(Set.countable_singleton (0 : E)).ae_not_mem μ] with x hx
  exact unitaryLift_ne hx

private theorem density_sigma [SigmaFinite μ] : SigmaFinite (fromDensity μ d) := by
  apply SigmaFinite.of_map _ emb_val.measurable.aemeasurable
  rw [density_map]
  infer_instance

private theorem density_transport (hd : Measurable d) (hp : ∀ x, 0 ≤ d x) (f : Eˣ → ℂ) :
    (∫ x, f x ∂fromDensity μ d) = ∫ x, d x • f (unitaryLift x) ∂μ := by
  have h := emb_val.integral_map (μ := fromDensity μ d) (fun x => f (unitaryLift x))
  rw [density_map, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [unitaryLift_val, ENNReal.toReal_ofReal (hp _)] using h.symm

private theorem density_integrable (hd : Measurable d) (hp : ∀ x, 0 ≤ d x) (f : Eˣ → ℂ) :
    Integrable f (fromDensity μ d) ↔ Integrable (fun x => d x • f (unitaryLift x)) μ := by
  have h := emb_val.integrable_map_iff (μ := fromDensity μ d) (g := fun x => f (unitaryLift x))
  rw [density_map, integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [Function.comp_def, unitaryLift_val, ENNReal.toReal_ofReal (hp _)] using h.symm

private theorem density_left (hd : Measurable d) (n : ℕ)
    (hs : ∀ a : Eˣ, μ.map (fun x => a.val * x) = ENNReal.ofReal ((‖a.val‖ ^ n)⁻¹) • μ)
    (he : ∀ (a : Eˣ) (x : E), d x = ‖a.val‖ ^ n * d (a.val * x)) :
    (fromDensity μ d).IsMulLeftInvariant := by
  constructor
  intro a
  let m := fun x : E => a.val * x
  have hm : Measurable m := (continuous_const.mul continuous_id).measurable
  let w := fun x => ENNReal.ofReal (d x)
  have hw : Measurable w := hd.ennreal_ofReal
  have hinv : (μ.withDensity w).map m = μ.withDensity w := by
    ext1 s hs'
    rw [map_apply hm hs', withDensity_apply _ (hm hs'), withDensity_apply _ hs']
    have he' (x : E) : w x = ENNReal.ofReal (‖a.val‖ ^ n) * w (m x) := by
      unfold w m
      rw [he a x, ENNReal.ofReal_mul (by positivity)]
    calc
      _ = ∫⁻ x in m ⁻¹' s, ENNReal.ofReal (‖a.val‖ ^ n) * w (m x) ∂μ :=
        lintegral_congr fun x => he' x
      _ = _ := by
        rw [lintegral_const_mul _ (show Measurable (fun x => w (m x)) from hw.comp hm), ← setLIntegral_map hs' hw hm]
        unfold m
        rw [hs a, setLIntegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr a.ne_zero)),
          ENNReal.ofReal_one, one_mul]
  have hmul : Measurable (fun x : Eˣ => a * x) := (continuous_const.mul continuous_id).measurable
  have back (ν : Measure Eˣ) : (ν.map Units.val).map unitaryLift = ν := by
    rw [map_map unitaryLift_measurable emb_val.measurable]
    simpa only [Function.comp_def, unitaryLift_val] using (map_id' (μ := ν))
  apply (back _).symm.trans
  rw [map_map emb_val.measurable hmul]
  change ((fromDensity μ d).map (m ∘ Units.val)).map unitaryLift = _
  rw [← map_map hm emb_val.measurable, density_map]
  exact congrArg (Measure.map unitaryLift) hinv

private theorem density_mass (s : Set E) (hs : MeasurableSet s) (hp : ∀ x, 0 ≤ d x)
    (c : ℝ) (hc : c ≠ 0) (hi : (∫ x in s, d x ∂μ) = c) :
    fromDensity μ d (Units.val ⁻¹' s) = ENNReal.ofReal c := by
  rw [← map_apply emb_val.measurable hs, density_map, withDensity_apply _ hs, ← hi]
  exact (ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (hi.trans_ne hc)) (.of_forall hp)).symm

end Density

theorem unitaryRealBorel : BorelSpace ℝˣ := borel_units ℝ
attribute [scoped instance] unitaryRealBorel
theorem unitaryComplexBorel : BorelSpace ℂˣ := borel_units ℂ
attribute [scoped instance] unitaryComplexBorel

noncomputable def unitaryRealMeasure : Measure ℝˣ :=
  fromDensity volume (fun x : ℝ => 1 / |x|)

theorem unitary_real_sigma : SigmaFinite unitaryRealMeasure :=
  density_sigma volume (fun x : ℝ => 1 / |x|)
attribute [scoped instance] unitary_real_sigma

theorem unitary_real_transport (f : ℝˣ → ℂ) :
    (∫ x, f x ∂unitaryRealMeasure) = ∫ x : ℝ, (1 / |x|) • f (unitaryLift x) :=
  density_transport volume (fun x : ℝ => 1 / |x|) (by fun_prop) (fun _ => by positivity) f

theorem unitary_real_integrable_iff (f : ℝˣ → ℂ) :
    Integrable f unitaryRealMeasure ↔ Integrable (fun x : ℝ => (1 / |x|) • f (unitaryLift x)) :=
  density_integrable volume (fun x : ℝ => 1 / |x|) (by fun_prop) (fun _ => by positivity) f

theorem unitary_real_left : unitaryRealMeasure.IsMulLeftInvariant := by
  refine density_left volume (fun x : ℝ => 1 / |x|) (by fun_prop)
    1 unitary_real_scaling ?_
  intro a x
  dsimp only
  have ha := abs_ne_zero.mpr a.ne_zero
  rw [Real.norm_eq_abs, abs_mul, pow_one]
  by_cases h : x = 0
  · simp [h]
  · field_simp
attribute [scoped instance] unitary_real_left

theorem unitary_real_mass :
    unitaryRealMeasure unitaryRealAnnulus = ENNReal.ofReal 2 :=
  density_mass volume (fun x : ℝ => 1 / |x|) {x : ℝ | |x| ∈ Set.Icc 1 (Real.exp 1)}
    (measurableSet_Icc.preimage continuous_abs.measurable) (fun _ => by positivity)
    2 (by positivity) unitary_real_box

noncomputable def unitaryComplexMeasure : Measure ℂˣ :=
  fromDensity volume (fun x : ℂ => 2 / ‖x‖ ^ 2)

theorem unitary_complex_sigma : SigmaFinite unitaryComplexMeasure :=
  density_sigma volume (fun x : ℂ => 2 / ‖x‖ ^ 2)
attribute [scoped instance] unitary_complex_sigma

theorem unitary_complex_transport (f : ℂˣ → ℂ) :
    (∫ x, f x ∂unitaryComplexMeasure) = ∫ x : ℂ, (2 / ‖x‖ ^ 2) • f (unitaryLift x) :=
  density_transport volume (fun x : ℂ => 2 / ‖x‖ ^ 2) (by fun_prop) (fun _ => by positivity) f

theorem unitary_complex_integrable_iff (f : ℂˣ → ℂ) :
    Integrable f unitaryComplexMeasure ↔ Integrable (fun x : ℂ => (2 / ‖x‖ ^ 2) • f (unitaryLift x)) :=
  density_integrable volume (fun x : ℂ => 2 / ‖x‖ ^ 2) (by fun_prop) (fun _ => by positivity) f

theorem unitary_complex_left : unitaryComplexMeasure.IsMulLeftInvariant := by
  refine density_left volume (fun x : ℂ => 2 / ‖x‖ ^ 2) (by fun_prop)
    2 unitary_complex_scaling ?_
  intro a x
  dsimp only
  have ha := norm_ne_zero_iff.mpr a.ne_zero
  rw [norm_mul, mul_pow]
  by_cases h : x = 0
  · simp [h]
  · field_simp
    ring
attribute [scoped instance] unitary_complex_left

theorem unitary_complex_mass :
    unitaryComplexMeasure unitaryComplexAnnulus = ENNReal.ofReal (4 * π) :=
  density_mass volume (fun x : ℂ => 2 / ‖x‖ ^ 2) {x : ℂ | ‖x‖ ∈ Set.Icc 1 (Real.exp 1)}
    (measurableSet_Icc.preimage continuous_norm.measurable) (fun _ => by positivity)
    (4 * π) (by positivity) unitary_complex_box

end Manin
