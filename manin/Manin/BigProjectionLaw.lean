import Manin.BigFiberDensity
import Manin.BigFiberContinuous
import Manin.BigEulerBridge

/-! Theorem 10.1. The local factor in the coefficient ratio is a
continuous density for the pushforward to the space of fibers. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
    [MeasurableSpace N] {M : Subgroup N} [MeasurableSpace (BigQuotient M)]
    [TopologicalSpace (BigQuotient M)]
    {dm : Measure M} {dy : Measure (BigQuotient M)} [SFinite dm] [SFinite dy]
    {dg : Measure N} {u : N → J → ℝ}
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))

theorem big_projection_law
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {ξ : N → A}
    {η : Measure N} [IsFiniteMeasure η]
    (hℓ : ∀ j, 0 < ℓ j) (hdg : dg ≠ 0)
    (he : Measurable (bigProduct σ hs)) (hdis : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hp : Measurable (bigProjection M))
    (hu : Measurable u) (hlower : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j)
    (hη : η = bumpMeasure dg (fun g => Real.exp (-(∑ j, κ j * u g j))))
    (hr : LocalMetricRatios (fun g (_ : Unit) => ∑ j, ℓ j * u g j) (fun g _ => ξ g))
    (hσ : Continuous σ) :
    let I := (bigBaseWeight ℓ κ dg u).real univ
    let D := fun y => (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))).real univ
    0 < I ∧ (∀ y, 0 < D y) ∧ Continuous (fun y => D y / I) ∧
      (peyreProbability (bigBaseWeight ℓ κ dg u)).map (bigProjection M) =
        dy.withDensity (fun y => ENNReal.ofReal (D y / I)) := by
  intro I D
  obtain ⟨ha,hb⟩ := big_exceptional_of_ratios ℓ κ σ hs hℓ hdg he hdis hu hlower hη hr
  letI := ha.finite
  letI : ∀ y, IsFiniteMeasure (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))) :=
    fun y => (hb y).finite
  have hi : 0 < I := by
    rw [show I = _ from big_base_weight_mass ℓ κ dg hu]
    exact ha.positive
  refine ⟨hi,?_,?_,big_fiber_density ℓ κ σ hs he hdis hp hu hi⟩
  · intro y
    have hm : Measurable (fun x : M => u ((x : N) * σ y)) :=
      hu.comp (he.comp (measurable_id.prodMk measurable_const))
    rw [show D y = _ from big_base_weight_mass ℓ κ dm hm]
    exact (hb y).positive
  · exact (big_fiber_continuous_of_law ℓ κ σ hσ hr hb).div_const I

end Manin
