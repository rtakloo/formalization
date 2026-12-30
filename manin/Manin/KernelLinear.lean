import Manin.KernelBounds
import Manin.KernelAlgebra

/-! §3. Addition and subtraction of convolution operators correspond
to the same operations on their representing complex measures. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {A B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)} {m n : ComplexMeasure W}

/-- The embeddings of both summands allow integrable weights that are
only almost everywhere strongly measurable on their source spaces. -/
theorem kernelMeasure_add (hA : KernelMeasure A m) (hB : KernelMeasure B n) :
    KernelMeasure (A + B) (m + n) := by
  obtain ⟨Y, mY, μ, u, χ, hu, hχ, hA, rfl⟩ := hA
  obtain ⟨Z, mZ, ν, v, ψ, hv, hψ, hB, rfl⟩ := hB
  have el : MeasurableEmbedding (Sum.inl : Y → Y ⊕ Z) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩
  have er : MeasurableEmbedding (Sum.inr : Z → Y ⊕ Z) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
  let l : Measure (Y ⊕ Z) := μ.map Sum.inl
  let r : Measure (Y ⊕ Z) := ν.map Sum.inr
  have hu' : Measurable (Sum.elim u v) := hu.sumElim hv
  have hl : Integrable (Sum.elim χ ψ) l := el.integrable_map_iff.mpr hχ
  have hr : Integrable (Sum.elim χ ψ) r := er.integrable_map_iff.mpr hψ
  refine ⟨Y ⊕ Z, inferInstance, l + r, Sum.elim u v, Sum.elim χ ψ,
    hu', hl.add_measure hr, ?_, ?_⟩
  · intro F t
    change A F t + B F t = _
    rw [hA, hB, integral_add_measure (integrable_shifted_box hu' hl F t)
      (integrable_shifted_box hu' hr F t)]
    unfold l r
    rw [el.integral_map, er.integral_map]
    rfl
  · apply VectorMeasure.ext
    intro s hs
    have hi {ρ : Measure (Y ⊕ Z)} (hρ : Integrable (Sum.elim χ ψ) ρ) :
        Integrable (fun y => Sum.elim χ ψ y *
          s.indicator (fun _ => (1 : ℂ)) (Sum.elim u v y)) ρ := by
      refine (hρ.indicator (hu' hs)).congr (Eventually.of_forall fun y => ?_)
      by_cases hy : Sum.elim u v y ∈ s <;> simp [Set.indicator, hy]
    rw [VectorMeasure.add_apply, boxMeasure_apply hu hχ hs, boxMeasure_apply hv hψ hs,
      boxMeasure_apply hu' (hl.add_measure hr) hs, integral_add_measure (hi hl) (hi hr)]
    unfold l r
    rw [el.integral_map, er.integral_map]
    rfl

omit [BorelSpace W] in
theorem kernelMeasure_neg (hA : KernelMeasure A m) : KernelMeasure (-A) (-m) := by
  obtain ⟨Y, mY, μ, u, χ, hu, hχ, hA, rfl⟩ := hA
  refine ⟨Y, mY, μ, u, -χ, hu, hχ.neg, ?_, ?_⟩
  · intro F t
    change -(A F t) = _
    rw [hA]
    simp only [Pi.neg_apply, neg_mul, integral_neg]
  · apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.neg_apply, boxMeasure_apply hu hχ hs,
      boxMeasure_apply hu hχ.neg hs]
    simp only [Pi.neg_apply, neg_mul, integral_neg]

theorem kernelMeasure_sub (hA : KernelMeasure A m) (hB : KernelMeasure B n) :
    KernelMeasure (A - B) (m - n) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact kernelMeasure_add hA (kernelMeasure_neg hB)

theorem kernelMeasure_finset_sum {ι : Type*} {A : ι → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    {m : ι → ComplexMeasure W} (s : Finset ι) (h : ∀ i ∈ s, KernelMeasure (A i) (m i)) :
    KernelMeasure (∑ i ∈ s, A i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact kernelMeasure_zero W
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact kernelMeasure_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Manin
