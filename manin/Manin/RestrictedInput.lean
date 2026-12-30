import Manin.RestrictedMeasure
import Manin.TwistedProduct

/-! §3. Fix an enumerated family of good places and a single reference
system. Unitary phases are integrable locally and globally have norm one. -/

namespace Manin

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {S : ∀ i, Set (X i)} {χ : ∀ i, X i → ℂ}

theorem integrable_unit_phase (hm : ∀ i, Measurable (χ i))
    (hn : ∀ i x, ‖χ i x‖ = 1) (i : ℕ) : Integrable (χ i) (μ i) :=
  (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable
    (Eventually.of_forall fun x => (hn i x).le)

omit [∀ i, MeasurableSpace (X i)] in
theorem norm_restricted_phase (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1)
    (hn : ∀ i x, ‖χ i x‖ = 1) (y : ↥(restrictedSpace S)) :
    ‖∏' i, χ i (y.val i)‖ = 1 := by
  obtain ⟨n,hy⟩ := eventually_atTop.mp y.property
  rw [tprod_eq_prod_of_mem_referenceCylinder
    (p := fun i (x : ↥(restrictedSpace S)) => x.val i) (y := y) (n := n) h1 hy,norm_prod]
  exact Finset.prod_eq_one fun i _ => hn i _

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] {u : ∀ i, X i → W} (hp : ∀ i, μ i (S i) ≠ 0)
    (hS : ∀ i, MeasurableSet (S i)) (hs : Summable fun i => ‖(μ i).real (S i) - 1‖)

theorem measurable_restricted_height (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) :
    Measurable (fun y : ↥(restrictedSpace S) => ∑' i, u i (y.val i)) :=
  measurable_reference_shift (p := fun i (y : ↥(restrictedSpace S)) => y.val i)
    (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) hu h0 (fun y => y.property)

theorem measurable_restricted_phase (hm : ∀ i, Measurable (χ i))
    (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1) :
    Measurable (fun y : ↥(restrictedSpace S) => ∏' i, χ i (y.val i)) :=
  measurable_reference_phase (p := fun i (y : ↥(restrictedSpace S)) => y.val i)
    (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) hm h1 (fun y => y.property)

theorem untwisted_cylinderFormula (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) :
    CylinderFormula (restrictedMeasure hp hS hs) (fun y => ∑' i, u i (y.val i))
      (fun _ => 1) (referenceCylinder (fun i (y : ↥(restrictedSpace S)) => y.val i) S)
      (fun i => (μ i).real (S i))
      (fun i => boxOperator (hu i) (integrable_const (μ := μ i) (1 : ℂ))) := by
  simpa only [tprod_one] using restrictedMeasure_cylinderFormula hp hS hs hu
    (χ := fun _ _ => 1) (fun _ => measurable_const) (fun _ => integrable_const _)
    h0 (fun _ _ _ => rfl)

end Manin
