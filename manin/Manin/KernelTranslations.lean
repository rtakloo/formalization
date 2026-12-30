import Manin.ContactError
import Manin.Orthant
import Manin.WindowStable

/-! §3, (3.5). Convolution of a finite kernel with a finite portion of
the ideal sum. Retain equal shifts with their own individual weights. -/

namespace Manin
open MeasureTheory Set
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ComplexMeasure W} {α : Type*}

theorem kernelMeasure_translate (h : KernelMeasure A m) (w : W) (z : ℂ) :
    KernelMeasure (A * atomShift w z) (z • m.map (fun x => x + w)) := by
  obtain ⟨Y,mY,μ,u,χ,hu,hi,he,rfl⟩ := h
  have hv : Measurable (fun y => u y + w) := hu.add_const _
  refine ⟨Y,mY,μ,fun y => u y + w,fun y => z * χ y,hv,hi.const_mul z,?_,?_⟩
  · intro F t
    change A (atomShift w z F) t = _
    rw [he]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [atomShift_apply, sub_add_eq_sub_sub]
    ring
  · apply VectorMeasure.ext
    intro s hs
    have hf : Measurable (fun x : W => x + w) := measurable_id.add_const _
    rw [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hf hs, smul_eq_mul,
      boxMeasure_apply hu hi (hf hs),boxMeasure_apply hv (hi.const_mul z) hs,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc]
    by_cases hy : u y + w ∈ s <;> simp [Set.indicator,hy]

theorem kernelMeasure_finite_translates (h : KernelMeasure A m)
    (ℓ : α → W) (a : α → ℂ) (T : Finset α) :
    KernelMeasure (A * ∑ i ∈ T, atomShift (ℓ i) (a i))
      (∑ i ∈ T, a i • m.map (fun x => x + ℓ i)) := by
  rw [Finset.mul_sum]
  exact kernelMeasure_finset_sum T fun i _ => kernelMeasure_translate h (ℓ i) (a i)

omit [BorelSpace W] in
theorem finite_translates_apply (ℓ : α → W) (a : α → ℂ) (T : Finset α)
    (m : ComplexMeasure W) [MeasurableAdd W] {s : Set W} (hs : MeasurableSet s) :
    (∑ i ∈ T, a i • m.map (fun x => x + ℓ i)) s =
      ∑ i ∈ T, a i * m ((fun x => x + ℓ i) ⁻¹' s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hf : Measurable (fun x => x + ℓ i) := measurable_id.add_const _
    rw [Finset.sum_insert hi,Finset.sum_insert hi,VectorMeasure.add_apply, ih,
      VectorMeasure.smul_apply, VectorMeasure.map_apply _ hf hs]
    rfl

end Manin
