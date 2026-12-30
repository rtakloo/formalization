import Manin.ContactError
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! §3, (3.5). A finite complex measure on the space of shifts acts by
convolution. The action of the regularized limit is exactly this action. -/

namespace Manin
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

omit [NormedAddCommGroup W] [BorelSpace W] in
theorem boxMeasure_const_apply (μ : Measure W) [IsFiniteMeasure μ] (z : ℂ)
    {s : Set W} (hs : MeasurableSet s) :
    boxMeasure μ id (fun _ => z) s = (μ.real s : ℂ) * z := by
  rw [boxMeasure, VectorMeasure.map_apply _ measurable_id hs, Set.preimage_id,
    withDensityᵥ_apply (integrable_const _) hs, setIntegral_const, Complex.real_smul]

omit [NormedAddCommGroup W] [BorelSpace W] in
theorem signedMeasure_real_parts (m : SignedMeasure W) {s : Set W} (hs : MeasurableSet s) :
    m s = m.toJordanDecomposition.posPart.real s - m.toJordanDecomposition.negPart.real s := by
  exact (congrArg (fun n : SignedMeasure W => n s)
    m.toSignedMeasure_toJordanDecomposition.symm).trans (Measure.toSignedMeasure_sub_apply hs)

theorem exists_operator_of_complexMeasure (m : ComplexMeasure W) :
    ∃ A, KernelMeasure A m := by
  have hk (μ : Measure W) [IsFiniteMeasure μ] (z : ℂ) :=
    kernelMeasure_boxOperator (u := id) (μ := μ) (χ := fun _ => z)
      measurable_id (integrable_const _)
  let a := ComplexMeasure.re m
  let b := ComplexMeasure.im m
  have H (s : SignedMeasure W) (z : ℂ) :=
    kernelMeasure_sub (hk s.toJordanDecomposition.posPart z) (hk s.toJordanDecomposition.negPart z)
  have h := kernelMeasure_add (H a 1) (H b Complex.I)
  have he : (boxMeasure a.toJordanDecomposition.posPart id (fun _ => (1 : ℂ)) -
        boxMeasure a.toJordanDecomposition.negPart id (fun _ => (1 : ℂ))) +
      (boxMeasure b.toJordanDecomposition.posPart id (fun _ => Complex.I) -
        boxMeasure b.toJordanDecomposition.negPart id (fun _ => Complex.I)) = m := by
    apply VectorMeasure.ext
    intro s hs
    simp only [VectorMeasure.add_apply,VectorMeasure.sub_apply,boxMeasure_const_apply _ _ hs,
      mul_one,← sub_mul,← Complex.ofReal_sub,← signedMeasure_real_parts _ hs]
    exact Complex.re_add_im (m s)
  rw [he] at h
  exact ⟨_,h⟩

variable {A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ComplexMeasure W}
    {T : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {M : ℕ → ComplexMeasure W}

theorem kernelMeasure_of_limit (h : ∀ i, KernelMeasure (T i) (M i))
    (ht : Tendsto T atTop (𝓝 A)) (hu : UniformSetLimit M m) :
    KernelMeasure A m := by
  obtain ⟨B,hB⟩ := exists_operator_of_complexMeasure m
  have hb (n : ℕ) : ‖T n - B‖ ≤ 4 * ‖T n - A‖ :=
    op_norm_of_partition (kernelMeasure_sub (h n) hB) (partitionVariationLE_error h ht hu (h n))
  have hl := le_of_tendsto_of_tendsto' (ht.sub_const B).norm
    ((ht.sub_const A).norm.const_mul 4) hb
  rw [sub_self,norm_zero,mul_zero] at hl
  have hab : A = B := sub_eq_zero.mp (norm_le_zero_iff.mp hl)
  rw [hab]
  exact hB

end Manin
