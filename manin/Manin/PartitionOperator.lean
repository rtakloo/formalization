import Manin.OperatorVariation

/-! §3. A local variation estimate bounds the convolution operator with
the same constant. Pass from simple functions to continuous tests by
dominated convergence against the representing density. -/

namespace Manin
open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {u : Y → W} {χ : Y → ℂ}
    {m : ComplexMeasure W} {C : ℝ}

omit [NormedAddCommGroup W] [BorelSpace W] in
theorem simple_box_bound (hu : Measurable u) (hχ : Integrable χ μ)
    (h : PartitionVariationLE (boxMeasure μ u χ) C) (f : SimpleFunc W ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ w, ‖f w‖ ≤ R) :
    ‖∫ y, χ y * f (u y) ∂μ‖ ≤ C * R := by
  classical
  let s (z : ℂ) := f ⁻¹' {z}
  have hs (z : ℂ) : MeasurableSet (s z) := f.measurableSet_fiber z
  have hb : ∑ z ∈ f.range, ‖boxMeasure μ u χ (s z)‖ ≤ C := by
    let e := (Fintype.equivFin ↥f.range).symm
    rw [← f.range.sum_coe_sort, ← e.sum_comp]
    apply h
    · exact fun _ => hs _
    · intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj =>
        hij (e.injective (Subtype.ext ((show f w = (e i).val from hi).symm.trans hj)))
  have he : (∫ y, χ y * f (u y) ∂μ) = ∑ z ∈ f.range, boxMeasure μ u χ (s z) * z := by
    have hi (z : ℂ) : Integrable (fun y => (u ⁻¹' s z).indicator χ y * z) μ :=
      (hχ.indicator (hu (hs z))).mul_const z
    have hz (z : ℂ) : boxMeasure μ u χ (s z) * z =
        ∫ y, (u ⁻¹' s z).indicator χ y * z ∂μ := by
      rw [boxMeasure, VectorMeasure.map_apply _ hu (hs z), withDensityᵥ_apply hχ (hu (hs z)),
        integral_mul_const, integral_indicator (hu (hs z))]
    simp_rw [hz]
    rw [← integral_finset_sum _ (fun z _ => hi z)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Finset.sum_eq_single_of_mem _ (f.mem_range_self (u y))]
    · rw [indicator_of_mem (show y ∈ u ⁻¹' s (f (u y)) from rfl)]
    · intro z _ hne
      rw [indicator_of_not_mem (show y ∉ u ⁻¹' s z from Ne.symm hne), zero_mul]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb hR))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [norm_mul]
  obtain ⟨w,rfl⟩ := SimpleFunc.mem_range.mp hz
  exact mul_le_mul_of_nonneg_left (hf w) (norm_nonneg _)

theorem op_norm_of_partition {A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)}
    (ha : KernelMeasure A m) (h : PartitionVariationLE m C) : ‖A‖ ≤ C := by
  obtain ⟨Y,mY,μ,u,χ,hu,hχ,he,rfl⟩ := ha
  have hC : 0 ≤ C := by
    simpa using h 0 (fun _ => ∅) (fun _ => MeasurableSet.empty)
      (fun i => Fin.elim0 i)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro F
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  rw [he]
  have hf : StronglyMeasurable (fun w => F (t-w)) :=
    (F.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable
  let s := hf.approxBounded ‖F‖
  have hs (n : ℕ) (w : W) : ‖s n w‖ ≤ ‖F‖ :=
    hf.norm_approxBounded_le (norm_nonneg _) n w
  have ht : Tendsto (fun n => ∫ y, χ y * s n (u y) ∂μ) atTop
      (𝓝 (∫ y, χ y * F (t-u y) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖χ y‖ * ‖F‖)
    · exact fun n => hχ.aestronglyMeasurable.mul
        (((s n).measurable.comp hu).aestronglyMeasurable)
    · exact hχ.norm.mul_const _
    · exact fun n => Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs n _) (norm_nonneg _)
    · exact Eventually.of_forall fun y =>
        (hf.tendsto_approxBounded_of_norm_le (x := u y) (F.norm_coe_le_norm _)).const_mul (χ y)
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n =>
    simple_box_bound hu hχ h (s n) (norm_nonneg F) (hs n))

end Manin
