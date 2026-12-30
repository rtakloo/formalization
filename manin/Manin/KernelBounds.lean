import Manin.OperatorVariation

/-! §3. Uniqueness of the measure for a finite convolution operator.
Quantitative control of the limiting measure and of the error of each
finite truncation in the total variation norm. -/

namespace Manin

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {A B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)} {m n : ComplexMeasure W}

theorem kernelMeasure_unique (h : KernelMeasure A m) (h' : KernelMeasure A n) : m = n := by
  apply VectorMeasure.ext
  intro s hs
  have hb := norm_kernelMeasure_sub_le h h' hs
  rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hb

omit [BorelSpace W] in
theorem kernelMeasure_zero (W : Type*) [NormedAddCommGroup W] [MeasurableSpace W] :
    KernelMeasure (0 : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) 0 := by
  refine ⟨Unit,inferInstance,Measure.dirac (),fun _ => 0,fun _ => 0,measurable_const,
    integrable_const _,?_,?_⟩
  · intro F t
    simp
  · apply VectorMeasure.ext
    intro s hs
    rw [boxMeasure_apply measurable_const (integrable_const _) hs]
    simp

theorem norm_kernelMeasure_le (h : KernelMeasure A m) {s : Set W} (hs : MeasurableSet s) :
    ‖m s‖ ≤ ‖A‖ := by
  simpa using norm_kernelMeasure_sub_le h (kernelMeasure_zero W) hs

variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {M : ι → ComplexMeasure W}
    {T : ι → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}

theorem partitionVariationLE_limit (h : ∀ i, KernelMeasure (T i) (M i))
    (ht : Tendsto T atTop (𝓝 A)) (hu : UniformSetLimit M m) :
    PartitionVariationLE m (4 * ‖A‖) := by
  apply partitionVariationLE_of_bound
  intro s hs
  exact le_of_tendsto_of_tendsto' (tendsto_of_uniformSetLimit hu hs).norm ht.norm
    (fun i => norm_kernelMeasure_le (h i) hs)

theorem partitionVariationLE_error (h : ∀ i, KernelMeasure (T i) (M i))
    (ht : Tendsto T atTop (𝓝 A)) (hu : UniformSetLimit M m) (hb : KernelMeasure B n) :
    PartitionVariationLE (n - m) (4 * ‖B - A‖) := by
  apply partitionVariationLE_of_bound
  intro s hs
  exact le_of_tendsto_of_tendsto' (tendsto_of_uniformSetLimit hu hs |>.const_sub (n s)).norm
    (ht.const_sub B).norm (fun i => norm_kernelMeasure_sub_le hb (h i) hs)

end Manin
