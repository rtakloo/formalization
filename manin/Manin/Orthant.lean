import Manin.LowerSets
import Manin.OperatorVariation

/-! §3, Lemma 3.3. A kernel respecting lower sets assigns zero to
every measurable subset of the complement of the closed positive cone.
This property persists under uniform convergence on measurable sets. -/

namespace Manin

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- Separate an inner closed approximation from the prescribed zero set
and the complement of an outer open approximation. -/
theorem exists_indicator_approx_off_closed (ν : Measure W) [IsFiniteMeasure ν]
    {s C : Set W} (hs : MeasurableSet s) (hC : IsClosed C) (hd : Disjoint s C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : W →ᵇ ℂ, (∀ x ∈ C, f x = 0) ∧
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂ν) ≤ ε := by
  have hh := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K, hKs, hK, hk⟩ := hs.exists_isClosed_diff_lt (measure_ne_top ν s) hh
  obtain ⟨V, hsV, hV, _, hv⟩ := hs.exists_isOpen_diff_lt (measure_ne_top ν s) hh
  have hdis : Disjoint (C ∪ Vᶜ) K :=
    disjoint_union_left.mpr ⟨hd.symm.mono_right hKs, disjoint_compl_left_iff.mpr (hKs.trans hsV)⟩
  obtain ⟨g, hg0, hg1, hg⟩ :=
    exists_continuous_zero_one_of_isClosed (hC.union hV.isClosed_compl) hK hdis
  have hg' (x : W) : ‖(g x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (hg x).2
  let f : W →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (g x : ℂ)) (Complex.continuous_ofReal.comp g.continuous) 1 hg'
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    change (g x : ℂ) = 0
    rw [show g x = 0 from hg0 (Or.inl hx), Complex.ofReal_zero]
  have hmeas := hV.measurableSet.diff hK.measurableSet
  have hb : ν (V \ K) ≤ ENNReal.ofReal ε := by
    have hu : V \ K ⊆ (V \ s) ∪ (s \ K) := by
      intro x hx
      by_cases h : x ∈ s
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩
    refine (measure_mono hu).trans ((measure_union_le _ _).trans ?_)
    exact (add_le_add hv.le hk.le).trans_eq (by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  have he : (∫ x, (V \ K).indicator (fun _ => (1 : ℝ)) x ∂ν) ≤ ε := by
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hε.le)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_const _).indicator hmeas) (Eventually.of_forall fun x => ?_)).trans he
  change ‖(g x : ℂ) - s.indicator (fun _ => (1 : ℂ)) x‖ ≤ _
  by_cases hx : x ∈ V
  · by_cases hxK : x ∈ K
    · simp [show g x = 1 from hg1 hxK, hKs hxK, hxK]
    rw [indicator_of_mem (show x ∈ V \ K from ⟨hx,hxK⟩)]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩
    · rw [indicator_of_not_mem hxs, sub_zero]
      exact hg' x
  · simp [show g x = 0 from hg0 (Or.inr hx), mt (@hsV x) hx, hx]

variable [PartialOrder W] [IsOrderedAddMonoid W]
    {A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)} {m : ComplexMeasure W}

theorem kernelMeasure_orthant (hm : KernelMeasure A m) (hA : RespectsLowerSets A)
    (hC : IsClosed (Ici (0 : W))) {s : Set W} (hs : MeasurableSet s)
    (hd : Disjoint s (Ici (0 : W))) : m s = 0 := by
  obtain ⟨Y,mY,μ,u,χ,hu,hχ,he,rfl⟩ := hm
  letI := isFiniteMeasure_boxDom (u := u) hχ
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨f,hf,hε⟩ := exists_indicator_approx_off_closed (boxDom μ u χ) hs hC hd (half_pos hp)
  let F : W →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun w => f (-w))
    (f.continuous.comp continuous_neg) ‖f‖ (fun w => f.norm_coe_le_norm _)
  have hzero : A F 0 = 0 := by
    rw [hA F 0 0 (fun w hw => hf (-w) (neg_nonneg.mpr hw)), map_zero A]
    rfl
  rw [he] at hzero
  simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, zero_sub, neg_neg] at hzero
  have ht := (norm_boxMeasure_sub_le hu hχ hs f).trans hε
  rw [hzero, sub_zero] at ht
  exact (not_le.mpr (half_lt_self hp)) ht

theorem orthant_of_uniformSetLimit {X ι : Type*} [MeasurableSpace X] [Preorder X] [Zero X]
    [SemilatticeSup ι] [Nonempty ι] {M : ι → ComplexMeasure X} {μ : ComplexMeasure X}
    (hu : UniformSetLimit M μ)
    (hM : ∀ i, ∀ s : Set X, MeasurableSet s → Disjoint s (Ici (0 : X)) → M i s = 0)
    {s : Set X} (hs : MeasurableSet s) (hd : Disjoint s (Ici (0 : X))) : μ s = 0 := by
  apply tendsto_nhds_unique (tendsto_of_uniformSetLimit hu hs)
  simp only [hM _ s hs hd]
  exact tendsto_const_nhds

theorem kernelMeasure_orthant_of_uniformSetLimit {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    {M : ι → ComplexMeasure W} {T : ι → (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)}
    (hu : UniformSetLimit M m) (hM : ∀ i, KernelMeasure (T i) (M i))
    (hT : ∀ i, RespectsLowerSets (T i)) (hC : IsClosed (Ici (0 : W))) {s : Set W}
    (hs : MeasurableSet s) (hd : Disjoint s (Ici (0 : W))) : m s = 0 :=
  orthant_of_uniformSetLimit hu (fun i _ => kernelMeasure_orthant (hM i) (hT i) hC) hs hd

end Manin
