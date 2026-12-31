import Manin.BigBase
import Manin.Motion
import Mathlib.MeasureTheory.Integral.Prod

/-! §10. At an exceptional place the height coordinates are bounded
below. A bound for each individual right translation suffices to pass
from almost every fiber to every fiber of the section. -/

namespace Manin
open MeasureTheory Set Filter
open scoped ENNReal

/-- Disintegrate an integrable function and choose a single good slice.
The comparison constant can depend on both points of the base. -/
theorem big_integrable_fibers {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] {dm : Measure X} {dy : Measure Y} [SFinite dm] [SFinite dy]
    {dg : Measure G} {e : X × Y → G} {f : G → ℝ}
    (hdg : dg ≠ 0) (he : Measurable e) (hdis : (dm.prod dy).map e = dg)
    (hf : Measurable f) (hi : Integrable f dg)
    (hc : ∀ y z, ∃ C : ℝ, ∀ x, ‖f (e (x,z))‖ ≤ C * f (e (x,y))) :
    dm ≠ 0 ∧ ∀ z, Integrable (fun x => f (e (x,z))) dm := by
  have hdy : dy ≠ 0 := by
    intro h
    apply hdg
    rw [← hdis,h,Measure.prod_zero,Measure.map_zero]
  haveI := ae_neBot.mpr hdy
  have hp : Integrable (f ∘ e) (dm.prod dy) := by
    rw [← hdis] at hi
    exact hi.comp_measurable he
  obtain ⟨y,hy⟩ := hp.prod_left_ae.exists
  constructor
  · intro h
    apply hdg
    rw [← hdis,h,Measure.zero_prod,Measure.map_zero]
  · intro z
    obtain ⟨C,hC⟩ := hc y z
    exact (hy.const_mul C).mono'
      (hf.comp (he.comp (measurable_id.prodMk (measurable_const (a := z))))).aestronglyMeasurable
      (Eventually.of_forall hC)

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

structure BigExceptionalLaw {G : Type*} [MeasurableSpace G]
    (dg : Measure G) (u : G → J → ℝ) : Prop where
  finite : IsFiniteMeasure (bigBaseWeight ℓ κ dg u)
  integrable : Integrable (fun g => (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ)) dg
  positive : 0 < ∫ g, (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ) ∂dg

section Full
variable {G : Type*} [MeasurableSpace G] {dg η : Measure G} {u : G → J → ℝ}

theorem big_exceptional_of_integrable (hdg : dg ≠ 0)
    (hi : Integrable (fun g => (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ)) dg) :
    BigExceptionalLaw ℓ κ dg u := by
  refine ⟨isFiniteMeasure_withDensity_ofReal hi.2,hi,?_⟩
  letI : NeZero dg := ⟨hdg⟩
  simp_rw [← Real.exp_mul] at hi ⊢
  exact integral_exp_pos hi

theorem big_exceptional_group [IsFiniteMeasure η]
    (hℓ : ∀ j, 0 < ℓ j) (hdg : dg ≠ 0) (hu : Measurable u)
    (hlower : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j)
    (hη : η = bumpMeasure dg (fun g => Real.exp (-(∑ j, κ j * u g j)))) :
    BigExceptionalLaw ℓ κ dg u := by
  choose r hr using hlower
  have hg : Integrable (fun g => bigGain ℓ κ (u g)) η := by
    refine (integrable_const (bigGain ℓ κ r)).mono'
      ((continuous_bigGain ℓ κ).measurable.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (big_gain_pos ℓ κ (u g)).le,bigGain,bigGain,
      Real.exp_le_exp,neg_le_neg_iff]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hr j g) (bigSlack_nonneg κ hℓ j)
  have hm : Measurable (fun g => Real.exp (-(∑ j, κ j * u g j))) :=
    (show Continuous (fun x : J → ℝ => Real.exp (-(∑ j, κ j * x j))) by
      fun_prop).measurable.comp hu
  rw [hη,bumpMeasure,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg
  apply big_exceptional_of_integrable ℓ κ hdg
  simpa only [big_gain_height,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] using hg

end Full

section Fibers

variable {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] {dm : Measure M} {dy : Measure (BigQuotient M)}
    [SFinite dm] [SFinite dy] {dg : Measure N} {u : N → J → ℝ}
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))

theorem big_exceptional_fiber (hdg : dg ≠ 0)
    (he : Measurable (bigProduct σ hs)) (hdis : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hu : Measurable u)
    (hi : Integrable (fun g => (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ)) dg)
    (ht : ∀ k : N, ∃ R : ℝ, ∀ g, ‖(∑ j, ℓ j * u (g*k) j) - ∑ j, ℓ j * u g j‖ ≤ R) :
    ∀ y, BigExceptionalLaw ℓ κ dm (fun x : M => u ((x : N) * σ y)) := by
  let H := fun g => ∑ j, ℓ j * u g j
  let f := fun g => (Real.exp (H g)) ^ (-bigA ℓ κ)
  have hf : Measurable f := by
    unfold f H
    simp_rw [← Real.exp_mul]
    exact (show Continuous (fun t : J → ℝ =>
      Real.exp ((∑ j, ℓ j * t j) * (-bigA ℓ κ))) by fun_prop).measurable.comp hu
  have hc (y z : BigQuotient M) : ∃ C : ℝ, ∀ x : M,
      ‖f (bigProduct σ hs (x,z))‖ ≤ C * f (bigProduct σ hs (x,y)) := by
    obtain ⟨R,hR⟩ := ht ((σ y)⁻¹ * σ z)
    refine ⟨Real.exp (R * |bigA ℓ κ|),fun x => ?_⟩
    have hb : |H ((x : N) * σ z) - H ((x : N) * σ y)| ≤ R := by
      rw [big_fiber_translate σ x y z,← Real.norm_eq_abs]
      exact hR _
    change ‖(Real.exp (H ((x : N) * σ z))) ^ (-bigA ℓ κ)‖ ≤
      _ * (Real.exp (H ((x : N) * σ y))) ^ (-bigA ℓ κ)
    rw [← Real.exp_mul,← Real.exp_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  obtain ⟨hm,hy⟩ := big_integrable_fibers hdg he hdis hf hi hc
  exact fun y => big_exceptional_of_integrable ℓ κ hm (hy y)

/-- Compactness controls each fixed section displacement. Neither the
base nor the set of section values has to be compact. -/
theorem big_exceptional_of_ratios [TopologicalSpace N]
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {ξ : N → A}
    {η : Measure N} [IsFiniteMeasure η]
    (hℓ : ∀ j, 0 < ℓ j) (hdg : dg ≠ 0)
    (he : Measurable (bigProduct σ hs)) (hdis : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hu : Measurable u) (hlower : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j)
    (hη : η = bumpMeasure dg (fun g => Real.exp (-(∑ j, κ j * u g j))))
    (hr : LocalMetricRatios (fun g (_ : Unit) => ∑ j, ℓ j * u g j) (fun g _ => ξ g)) :
    BigExceptionalLaw ℓ κ dg u ∧
      ∀ y, BigExceptionalLaw ℓ κ dm (fun x : M => u ((x : N) * σ y)) := by
  have h := big_exceptional_group ℓ κ hℓ hdg hu hlower hη
  refine ⟨h,big_exceptional_fiber ℓ κ σ hs hdg he hdis hu h.integrable ?_⟩
  intro k
  obtain ⟨R,hR⟩ := bounded_variation_of_ratios hr (isCompact_singleton (x := k))
  exact ⟨R,fun g => hR k (mem_singleton k) g ()⟩

end Fibers

end Manin
