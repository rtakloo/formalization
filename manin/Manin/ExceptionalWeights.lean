import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! §3. Group the finitely many exceptional places into one shift and
one integrable weight. The product integral also covers the empty family. -/

namespace Manin

open MeasureTheory Filter

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ i, MeasurableSpace (X i)]
    {φ ξ : ∀ i, X i → ℂ} {C : S → ℝ}

theorem measurable_exceptional_shift {W : Type*} [AddCommMonoid W] [MeasurableSpace W]
    [MeasurableAdd₂ W] {v : ∀ i, X i → W} (hv : ∀ i, Measurable (v i)) :
    Measurable (fun y : ∀ i, X i => ∑ i, v i (y i)) :=
  Finset.measurable_sum _ fun i _ => (hv i).comp (measurable_pi_apply i)

theorem measurable_exceptional_weight (hm : ∀ i, Measurable (fun x => φ i x * ξ i x)) :
    Measurable (fun y : ∀ i, X i => ∏ i, (φ i (y i) * ξ i (y i))) :=
  Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)

omit [∀ i, MeasurableSpace (X i)] in
theorem norm_exceptional_weight_le (hξ : ∀ i x, ‖ξ i x‖ = 1) (hφ : ∀ i x, ‖φ i x‖ ≤ C i)
    (y : ∀ i, X i) :
    ‖∏ i, (φ i (y i) * ξ i (y i))‖ ≤ ∏ i, C i := by
  rw [norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul, hξ, mul_one]
  exact hφ i (y i)

theorem integrable_exceptional_weight (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
    (hm : ∀ i, Measurable (fun x => φ i x * ξ i x))
    (hξ : ∀ i x, ‖ξ i x‖ = 1) (hφ : ∀ i x, ‖φ i x‖ ≤ C i) :
    Integrable (fun y : ∀ i, X i => ∏ i, (φ i (y i) * ξ i (y i))) (Measure.pi ν) :=
  (integrable_const (∏ i, C i)).mono' (measurable_exceptional_weight hm).aestronglyMeasurable
    (Eventually.of_forall (norm_exceptional_weight_le hξ hφ))

theorem integral_exceptional_weight (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
    (φ ξ : ∀ i, X i → ℂ) :
    (∫ y : ∀ i, X i, ∏ i, (φ i (y i) * ξ i (y i)) ∂Measure.pi ν) =
      ∏ i, ∫ x, φ i x * ξ i x ∂ν i := by
  letI : ∀ i, MeasureSpace (X i) := fun i => ⟨ν i⟩
  letI : ∀ i, SigmaFinite (volume : Measure (X i)) := fun i =>
    inferInstanceAs (SigmaFinite (ν i))
  exact integral_fintype_prod_eq_prod S (E := X) (fun i x => φ i x * ξ i x)

end Manin
