import Manin.BigPrefix
import Manin.BigProductDensity

/-! On the restricted product, compare only the raw marginals on
reference cylinders. The measure of each unit tail is one. No finite
total mass is assumed for the original local Haar measures. -/
namespace Manin
open MeasureTheory Filter Set
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {R : ∀ i, Set (X i)}
    {m : Measure ↥(restrictedSpace R)}
    (dg : ∀ i, Measure (X i)) [∀ i, SigmaFinite (dg i)] (w : ∀ i, X i → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i x, 0 ≤ w i x)
    (hi : ∀ i, Integrable (w i) (dg i))
    (hR : ∀ i, MeasurableSet (R i)) (hu : ∀ i, ∀ x ∈ R i, w i x = 1)
    (hm : ∀ n, (m.restrict (bigStage R n)).map (bigPrefix R n) =
      Measure.pi (fun i : Fin n => dg i))

omit [∀ i, MeasurableSpace (X i)] in
include hu in
theorem big_stage_product {x : ↥(restrictedSpace R)} {n : ℕ} (hx : x ∈ bigStage R n) :
    (∏' i, w i (x.val i)) = ∏ i : Fin n, w i (x.val i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => w i (x.val i)) n]
  exact tprod_eq_prod fun i hi => hu i _ (hx i (le_of_not_gt (mt Finset.mem_range.mpr hi)))

include hw hu in
theorem big_stage_measurable :
    Measurable (fun x : ↥(restrictedSpace R) => ∏' i, w i (x.val i)) := by
  refine measurable_of_tendsto_metrizable (f := fun n (x : ↥(restrictedSpace R)) =>
    ∏ i : Fin n, w i (x.val i)) (fun n => Finset.measurable_prod _ fun i _ =>
      (hw i).comp ((measurable_pi_apply i.val).comp measurable_subtype_coe))
    (tendsto_pi_nhds.mpr ?_)
  intro x
  exact tendsto_const_nhds.congr' ((eventually_mem_referenceCylinder
    (p := fun i (y : ↥(restrictedSpace R)) => y.val i) (S := R) (fun y => y.property) x).mono
    fun _ hx => big_stage_product w hu hx)

include hw hn hi hR hu hm

theorem big_tilted_prefix (n : ℕ) :
    ((bumpMeasure m (fun x => ∏' i, w i (x.val i))).restrict (bigStage R n)).map
      (bigPrefix R n) = Measure.pi (fun i : Fin n => bumpMeasure (dg i) (w i)) := by
  let W := fun x : ∀ i : Fin n, X i => ∏ i : Fin n, w i (x i)
  have hW : Measurable W :=
    Finset.measurable_prod _ fun (i : Fin n) _ => (hw i).comp (measurable_pi_apply i)
  rw [← big_pi_density (fun i : Fin n => dg i) (fun i => w i) (fun i => hi i) (fun i => hn i),
    ← hm n,big_map_density (big_prefix_meas R n) hW]
  apply congrArg (Measure.map (bigPrefix R n))
  rw [bumpMeasure,restrict_withDensity (big_stage_meas hR n),bumpMeasure]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (big_stage_meas hR n)] with x hx
  exact congrArg ENNReal.ofReal (big_stage_product w hu hx)

theorem big_restricted_density {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    (he : ∀ i, μ i = bumpMeasure (dg i) (w i)) (hunit : ∀ i, μ i (R i) = 1)
    (hp : ∀ i, μ i (R i) ≠ 0) (hs : Summable fun i => ‖(μ i).real (R i) - 1‖) :
    bumpMeasure m (fun x => ∏' i, w i (x.val i)) = restrictedMeasure hp hR hs := by
  have hpre (n) :
      ((restrictedMeasure hp hR hs).restrict (bigStage R n)).map (bigPrefix R n) =
        Measure.pi (fun i : Fin n => μ i) := by
    simpa only [referenceTail,measureReal_def,hunit,ENNReal.toReal_one,tprod_one,
      ENNReal.ofReal_one,one_smul] using restrictedMeasure_marginal hp hR hs n
  symm
  refine big_prefix_unique hR (fun n => by rw [hpre]; infer_instance) fun n => ?_
  rw [hpre,big_tilted_prefix dg w hw hn hi hR hu hm]
  exact congrArg Measure.pi (funext fun i : Fin n => he i)

end Manin
