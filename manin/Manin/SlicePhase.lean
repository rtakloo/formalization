import Manin.SliceIterate
import Manin.CylinderApplication

/-! Proposition 6.1. Derive the test limit for one nontrivial phase
from one-place splittings, the operator estimates and the preceding stage. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped Classical

variable {ι J D X H E : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} [IsProbabilityMeasure π] {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} {l : Filter J} {c : ℝ} {R : H → X → X}
    {B bad : Finset ι} {φ : (∀ v, Y v) → ℂ}
    [SeminormedAddCommGroup E] [CompactSpace X] [OpensMeasurableSpace X]
    [∀ v, CompactSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [∀ i, IsFiniteMeasure (ν i)]
    {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {χ : H → ℂ}

theorem slice_phase_limit (eval : E → X → ℂ)
    (hc : 0 ≤ c) (hx : Measurable x) (hy : Measurable y)
    (hφ : Continuous φ) (hdep : DependsOn φ (↑B : Set ι))
    (hΩ : ∀ v, MeasurableSet (Ω v)) (hdiv : ¬ Summable (fun v => (m v).real (Ω v)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hΦ : P ∅ Φ)
    (hA : ∀ v ∉ bad, IsLocallyConstant (A v))
    (hstep : ∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ w, P S w → ∀ a : Y v,
      P (insert v S) (A v a w) ∧
      (a ∈ Ω v → ‖A v a w‖ ≤ ρ * ‖w‖) ∧ (a ∉ Ω v → ‖A v a w‖ ≤ ‖w‖))
    (hχ : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1) (hR : ∀ g, MeasurePreserving (R g) π π)
    (hrep : ∀ S w, P S w → Continuous (eval w) ∧ (‖w‖ ^ 2 = ∫ r, ‖eval w r‖ ^ 2 ∂π) ∧
      ∀ g r, eval w (R g r) = χ g * eval w r)
    (hs : ∀ i, ∀ v ∉ bad, SliceSplit (ν i) x y eval A P v)
    (ht : LowerStageTests m π x y ν l c R) :
    Tendsto (fun i => ∫ d, eval Φ (x d) * φ (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, eval Φ w ∂π) * ∫ a, φ a ∂Measure.infinitePi m)) := by
  rw [(central_mean_and_square hR hχ hne (hrep ∅ Φ hΦ).2.2).1,mul_zero,zero_mul]
  refine slice_vanishing_of_lower_stage m eval (tendsto_mass_of_lower_stage m ht) hc hx hy
    hφ hdep hΩ hdiv hρ hρ₁ hΦ hA hstep hχ hrep ?_ ht
  intro L hn hd i
  exact integral_sliceProduct hx hy hφ hdep hΦ hA
    (fun v hv S hS w hw a => (hstep v hv S hS w hw a).1)
    (fun S w hw => (hrep S w hw).1) (hs i) hn hd

end Manin
