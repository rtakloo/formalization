import Manin.BigArithmeticLaw
import Manin.BigSharpFamily

/-! Proposition 11.2. A single good-place listing from the arithmetic
presentation controls the tilted mass on every family of places. -/
namespace Manin
open MeasureTheory Set Filter Asymptotics

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : NilPlace K A → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {D : Type*} [MeasurableSpace D]
    {dx μ : ∀ i, Measure (X i)} {u : ∀ i, X i → J → ℝ}
    {dg : Measure D} {w : D → J → ℝ} {H : D → ℝ} {r : ∀ i, D → X i}

theorem big_arithmetic_mass (d : BigPlaceData ℓ κ F dx μ u dg w H r)
    (P : Set (NilPlace K A)) :
    (fun v : P => (μ v).real univ - 1) =O[cofinite] (fun v : P => (nilNorm v.val)⁻¹) := by
  obtain ⟨S,V,hcov,_,hV,_,hest⟩ := d.places ∅
  obtain ⟨ε,hε,he⟩ := hest
  letI : ∀ i, IsFiniteMeasure (μ i) := fun i => by
    rw [d.tilt i]
    exact (d.localLaw i).finite
  have hu (n : ℕ) : Measurable (fun x => bigHeightProjection ℓ κ (u (.inl (V n)) x)) :=
    (bigHeightProjection ℓ κ).continuous.measurable.comp (d.localMeas _)
  exact big_sharp_mass_of_localEstimate F (a := fun v => (μ v).real univ)
    (μ := fun n => μ (.inl (V n))) hV hcov hε hu he (fun _ => rfl) P

end Manin
