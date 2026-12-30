import Manin.Kernel
import Manin.MeasureOperator
import Manin.SetApprox
import Manin.VariationLimit

/-! §3. Recover a complex measure from a limit of finite weighted
translations. Approximation is against both dominating measures at once.
This avoids assuming that operator convergence alone supplies a measure. -/

namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]



def KernelMeasure (A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (m : ComplexMeasure W) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y)
    (u : Y → W) (χ : Y → ℂ), Measurable u ∧ Integrable χ μ ∧
    (∀ (F : W →ᵇ ℂ) (t : W), A F t = ∫ y, χ y * F (t - u y) ∂μ) ∧
    m = boxMeasure μ u χ

variable {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m n : ComplexMeasure W}

omit [BorelSpace W] in
theorem exists_kernelMeasure (h : HasKernel A) :
    ∃ m : ComplexMeasure W, KernelMeasure A m := by
  obtain ⟨Y,mY,μ,_,u,χ,hu,_,hχ,he⟩ := h
  exact ⟨boxMeasure μ u χ,Y,mY,μ,u,χ,hu,hχ,he,rfl⟩

omit [BorelSpace W] in
theorem kernelMeasure_mass (h : KernelMeasure A m) : m univ = A 1 0 := by
  obtain ⟨Y,mY,μ,u,χ,hu,hχ,he,rfl⟩ := h
  rw [boxMeasure_apply hu hχ MeasurableSet.univ, he]
  simp

theorem norm_kernelMeasure_sub_le (hA : KernelMeasure A m) (hB : KernelMeasure B n)
    {s : Set W} (hs : MeasurableSet s) : ‖m s - n s‖ ≤ ‖A - B‖ := by
  obtain ⟨Y,mY,μ,u,χ,hu,hχ,he,rfl⟩ := hA
  obtain ⟨Z,mZ,ν,v,ξ,hv,hξ,hf,rfl⟩ := hB
  letI := isFiniteMeasure_boxDom (u := u) hχ
  letI := isFiniteMeasure_boxDom (u := v) hξ
  by_contra! h
  let ε := (‖boxMeasure μ u χ s - boxMeasure ν v ξ s‖ - ‖A - B‖) / 3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨f,hfn,hμ,hν⟩ := exists_indicator_approx_pair (boxDom μ u χ) (boxDom ν v ξ) hs hε
  let F : W →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun w => f (-w))
    (f.continuous.comp continuous_neg) 1 (fun w => (f.norm_coe_le_norm _).trans hfn)
  have hF : ‖F‖ ≤ 1 := BoundedContinuousFunction.norm_le_of_nonempty.mpr
    (fun w => (f.norm_coe_le_norm (-w)).trans hfn)
  have ha : dist (boxMeasure μ u χ s) (A F 0) ≤ ε := by
    rw [dist_eq_norm, he]
    simpa only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, zero_sub, neg_neg]
      using (norm_boxMeasure_sub_le hu hχ hs f).trans hμ
  have hb : dist (B F 0) (boxMeasure ν v ξ s) ≤ ε := by
    rw [dist_comm, dist_eq_norm, hf]
    simpa only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, zero_sub, neg_neg]
      using (norm_boxMeasure_sub_le hv hξ hs f).trans hν
  have hab : dist (A F 0) (B F 0) ≤ ‖A - B‖ := by
    rw [dist_eq_norm]
    exact (((A-B) F).norm_coe_le_norm 0).trans (((A-B).le_opNorm F).trans
      (mul_le_of_le_one_right (norm_nonneg _) hF))
  have ht := dist_triangle (boxMeasure μ u χ s) (A F 0) (boxMeasure ν v ξ s)
  rw [dist_eq_norm] at ht
  unfold ε at ha hb
  linarith [dist_triangle (A F 0) (B F 0) (boxMeasure ν v ξ s)]

theorem variationLimit_of_kernelMeasure {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    {T : ι → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {M : ι → ComplexMeasure W} (h : ∀ i, KernelMeasure (T i) (M i))
    (ht : Tendsto T atTop (𝓝 A)) :
    ∃ μ : ComplexMeasure W, UniformSetLimit M μ ∧ VariationLimit M μ ∧ μ univ = A 1 0 := by
  have hc : UniformSetCauchy M := by
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε he
    refine ⟨N, fun i hi j hj s hs => (norm_kernelMeasure_sub_le (h i) (h j) hs).trans ?_⟩
    rw [← dist_eq_norm]
    exact (hN i hi j hj).le
  obtain ⟨μ,hμ,hv⟩ := exists_variationLimit hc
  refine ⟨μ,hμ,hv,tendsto_nhds_unique (tendsto_of_uniformSetLimit hμ MeasurableSet.univ) ?_⟩
  have he : Continuous (fun A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) => A 1 0) :=
    BoundedContinuousFunction.continuous_eval_const.comp (continuous_id.clm_apply continuous_const)
  exact (he.continuousAt.tendsto.comp ht).congr'
    (Eventually.of_forall fun i => (kernelMeasure_mass (h i)).symm)

end Manin
