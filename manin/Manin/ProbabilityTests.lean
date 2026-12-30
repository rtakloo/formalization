import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! §3, Proposition 3.1. Product tests on a probability product are
integrated on the coordinates on which they depend. -/

namespace Manin

open MeasureTheory

variable {Ω : Type*} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    (m : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (m v)]
    (s : Finset Ω) (ψ : ∀ v, X v → ℂ)

/-- Projection to the finite tuple reduces the formula to finite Fubini. -/
theorem integral_probability_tests (hm : ∀ v ∈ s, Measurable (ψ v)) :
    (∫ x, (∏ v ∈ s, ψ v (x v)) ∂Measure.infinitePi m) =
      ∏ v ∈ s, ∫ y, ψ v y ∂m v := by
  let f : (∀ v : s, X v) → ℂ := fun x => ∏ v : s, ψ v (x v)
  have hf : Measurable f :=
    Finset.measurable_prod _ fun v _ => (hm v v.property).comp (measurable_pi_apply v)
  calc
    _ = ∫ x, f (s.restrict x) ∂Measure.infinitePi m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (Finset.prod_attach s (fun v => ψ v (x v))).symm
    _ = ∫ x, f x ∂Measure.pi (fun v : s => m v) :=
      integral_restrict_infinitePi m hf.aestronglyMeasurable
    _ = ∏ v : s, ∫ y, ψ v y ∂m v := by
      letI : ∀ v : s, MeasureSpace (X v) := fun v => ⟨m v⟩
      letI : ∀ v : s, SigmaFinite (volume : Measure (X v)) := fun v =>
        inferInstanceAs (SigmaFinite (m v))
      exact integral_fintype_prod_eq_prod s (E := fun v => X v) (fun v => ψ v)
    _ = _ := Finset.prod_attach s (fun v => ∫ y, ψ v y ∂m v)

theorem hasProd_probability_tests (h1 : ∀ v ∉ s, ∀ y, ψ v y = 1) :
    HasProd (fun v => ∫ y, ψ v y ∂m v) (∏ v ∈ s, ∫ y, ψ v y ∂m v) := by
  refine hasProd_prod_of_ne_finset_one fun v hv => ?_
  simp [h1 v hv]

theorem tprod_probability_tests (h1 : ∀ v ∉ s, ∀ y, ψ v y = 1) :
    (∏' v, ∫ y, ψ v y ∂m v) = ∏ v ∈ s, ∫ y, ψ v y ∂m v :=
  (hasProd_probability_tests m s ψ h1).tprod_eq

theorem hasProd_probability_test_integral (hm : ∀ v ∈ s, Measurable (ψ v))
    (h1 : ∀ v ∉ s, ∀ y, ψ v y = 1) :
    HasProd (fun v => ∫ y, ψ v y ∂m v)
      (∫ x, (∏ v ∈ s, ψ v (x v)) ∂Measure.infinitePi m) := by
  rw [integral_probability_tests m s ψ hm]
  exact hasProd_probability_tests m s ψ h1

end Manin
