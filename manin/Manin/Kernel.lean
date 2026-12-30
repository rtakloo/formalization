import Manin.ConvolutionLimit

/-! §3. A finite weighted pushforward realizes an operator by translation
of its argument. For the adelic application all local integration spaces
can be taken in Type. -/

namespace Manin

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

def HasKernel (A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y), SFinite μ ∧
    ∃ (u : Y → W) (χ : Y → ℂ), Measurable u ∧ Measurable χ ∧ Integrable χ μ ∧
      ∀ (F : W →ᵇ ℂ) (t : W), A F t = ∫ y, χ y * F (t - u y) ∂μ

variable {A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)}

theorem hasKernel_boxOperator {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {u : Y → W} {χ : Y → ℂ} (hu : Measurable u) (hm : Measurable χ) (hχ : Integrable χ μ) :
    HasKernel (boxOperator hu hχ) :=
  ⟨Y,_,μ,inferInstance,u,χ,hu,hm,hχ,boxOperator_apply hu hχ⟩

theorem hasKernel_id (W : Type*) [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] :
    HasKernel (ContinuousLinearMap.id ℂ (W →ᵇ ℂ)) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => 0, fun _ => 1,
    measurable_const, measurable_const, integrable_const _, ?_⟩
  intro F t
  simp

omit [BorelSpace W] in
theorem hasKernel_smul (z : ℂ) (h : HasKernel A) : HasKernel (z • A) := by
  obtain ⟨Y, mY, μ, hμ, u, χ, hu, hm, hχ, he⟩ := h
  refine ⟨Y,mY,μ,hμ,u,fun y => z * χ y,hu,measurable_const.mul hm,hχ.const_mul z,?_⟩
  intro F t
  change z * A F t = _
  rw [he, ← integral_const_mul]
  simp only [mul_assoc]

theorem preservesBoxLimit_of_kernel [PartialOrder W] [IsOrderedAddMonoid W]
    [(atTop : Filter W).IsCountablyGenerated] (h : HasKernel A) : PreservesBoxLimit A := by
  obtain ⟨Y, mY, μ, hμ, u, χ, hu, hm, hχ, he⟩ := h
  have heq : A = boxOperator hu hχ := by ext F t; exact he F t
  rw [heq]
  exact preservesBoxLimit_boxOperator hu hχ

end Manin
