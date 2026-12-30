import Manin.Kernel
import Mathlib.MeasureTheory.Integral.Prod

/-! §3, Lemma 3.3, Step 2. A sum of weighted translation kernels uses
the disjoint union of source spaces. Composition uses their product. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {A B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)}

theorem hasKernel_add (hA : HasKernel A) (hB : HasKernel B) : HasKernel (A + B) := by
  obtain ⟨Y, mY, μ, hμ, u, χ, hu, hm, hχ, hA⟩ := hA
  obtain ⟨Z, mZ, ν, hν, v, ψ, hv, hn, hψ, hB⟩ := hB
  let l : Measure (Y ⊕ Z) := μ.map Sum.inl
  let r : Measure (Y ⊕ Z) := ν.map Sum.inr
  have hu' : Measurable (Sum.elim u v) := hu.sumElim hv
  have hm' : Measurable (Sum.elim χ ψ) := hm.sumElim hn
  have hl : Integrable (Sum.elim χ ψ) l :=
    (integrable_map_measure hm'.aestronglyMeasurable measurable_inl.aemeasurable).mpr hχ
  have hr : Integrable (Sum.elim χ ψ) r :=
    (integrable_map_measure hm'.aestronglyMeasurable measurable_inr.aemeasurable).mpr hψ
  refine ⟨Y ⊕ Z, inferInstance, l + r, inferInstance, Sum.elim u v, Sum.elim χ ψ,
    hu', hm', hl.add_measure hr, ?_⟩
  intro F t
  have hil := integrable_shifted_box hu' hl F t
  have hir := integrable_shifted_box hu' hr F t
  change A F t + B F t = _
  rw [hA, hB, integral_add_measure hil hir]
  unfold l r
  rw [integral_map measurable_inl.aemeasurable hil.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hir.aestronglyMeasurable]
  rfl

theorem hasKernel_comp [MeasurableAdd₂ W] (hA : HasKernel A) (hB : HasKernel B) :
    HasKernel (A.comp B) := by
  obtain ⟨Y, mY, μ, hμ, u, χ, hu, hm, hχ, hA⟩ := hA
  obtain ⟨Z, mZ, ν, hν, v, ψ, hv, hn, hψ, hB⟩ := hB
  have hu' : Measurable (fun p : Y × Z => u p.1 + v p.2) :=
    (hu.comp measurable_fst).add (hv.comp measurable_snd)
  have hm' : Measurable (fun p : Y × Z => χ p.1 * ψ p.2) :=
    (hm.comp measurable_fst).mul (hn.comp measurable_snd)
  refine ⟨Y × Z, inferInstance, μ.prod ν, inferInstance, _, _, hu', hm', hχ.mul_prod hψ, ?_⟩
  intro F t
  change A (B F) t = _
  rw [hA, integral_prod _ (integrable_shifted_box hu' (hχ.mul_prod hψ) F t)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hB, ← integral_const_mul]
  simp only [mul_assoc, sub_add_eq_sub_sub]

end Manin
