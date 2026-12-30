import Manin.SliceIndependence
import Manin.SliceNorm

/-! Proposition 6.1, Step 3. Integrate the deterministic contraction
bound with a test on disjoint coordinates. -/

namespace Manin
open MeasureTheory
open scoped Classical

variable {ι E : Type*} [SeminormedAddCommGroup E] {Y : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {B S : Finset ι}
    {f : (∀ v : B, Y v) → ℝ}

theorem slice_moment_bound (hBS : Disjoint B S)
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun y => f (B.restrict y)) (Measure.infinitePi m))
    (hΩ : ∀ v ∈ S, MeasurableSet (Ω v)) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {b : (∀ v, Y v) → ℝ} (hb : ∀ y, 0 ≤ b y) {D : ℝ}
    (hbound : ∀ y, b y ≤ D * ∏ v ∈ S, if y v ∈ Ω v then ρ ^ 2 else 1) :
    (∫ y, b y * f (B.restrict y) ∂Measure.infinitePi m) ≤
      D * ((∫ y, f (B.restrict y) ∂Measure.infinitePi m) *
        ∏ v ∈ S, (1 - (1 - ρ ^ 2) * (m v).real (Ω v))) := by
  let g (y : ∀ v, Y v) := ∏ v ∈ S, if y v ∈ Ω v then ρ ^ 2 else 1
  have hg : Measurable g := Finset.measurable_prod _ fun v hv =>
    Measurable.ite ((measurable_pi_apply v) (hΩ v hv)) measurable_const measurable_const
  have hg₀ (y) : 0 ≤ g y := Finset.prod_nonneg fun v _ => by
    split <;> simp [sq_nonneg]
  have hg₁ (y) : g y ≤ 1 := by
    refine Finset.prod_le_one (fun v _ => by split <;> simp [sq_nonneg]) ?_
    intro v _
    split
    · exact pow_le_one₀ hρ hρ₁.le
    · exact le_rfl
  have hgi : Integrable (fun y => f (B.restrict y) * g y) (Measure.infinitePi m) := by
    refine hi.mono' (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ _) (hg₀ y))]
    exact mul_le_of_le_one_right (hf₀ _) (hg₁ y)
  rw [← integral_slice_independent m hBS hf hΩ ρ, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
    mul_nonneg (hb y) (hf₀ _)) (hgi.const_mul D) (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mul_comm (f _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound y) (hf₀ _)

end Manin
