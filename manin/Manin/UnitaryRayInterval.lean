import Manin.UnitaryRayCount
import Manin.UnitaryRayDivision

namespace Manin
open Filter Topology
open scoped Classical NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
  {a b : ℝ} {I : Set ℝ}

/-- Any endpoint convention, including nonclosed intervals. -/
def UnitaryInterval (I : Set ℝ) (a b : ℝ) : Prop :=
  1 ≤ a ∧ a < b ∧ b ≤ 2 ∧ Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b

theorem unitary_interval_subset (hi : UnitaryInterval I a b) :
    I ⊆ Set.Icc 1 2 :=
  hi.2.2.2.2.trans (Set.Icc_subset_Icc hi.1 hi.2.2.1)

private theorem prefix_shift (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q)
    (c : NarrowClass q) {u : ℝ} (hu : 0 < u) (d : ℝ) :
    Tendsto (fun X : ℝ => ((unitaryRayPrefix c (u*X-d)).card : ℝ) / X) atTop
      (𝓝 (unitaryRayDensity q * u)) := by
  have ht : Tendsto (fun X : ℝ => u*X-d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_id.const_mul_atTop hu).eventually (eventually_ge_atTop (b+d))] with x hx
    exact le_sub_iff_add_le.mpr hx
  have hv : Tendsto (fun X : ℝ => (u*X-d)/X) atTop (𝓝 u) := by
    have H := (tendsto_const_nhds (x := u)).sub (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun X : ℝ => d / X) atTop (𝓝 0))
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [sub_div,mul_div_cancel_right₀ _ hX.ne']
  refine (((unitary_ray_prefix h c).comp ht).mul hv).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with X hX
  exact div_mul_div_cancel₀ (ne_of_gt hX)

theorem unitary_ray_interval (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q)
    (hi : UnitaryInterval I a b) (c : NarrowClass q) :
    Tendsto (fun X : ℝ => ((unitaryRayBox q c I X).card : ℝ) / X) atTop
      (𝓝 (unitaryRayDensity q * (b-a))) := by
  have ha : 0 < a := zero_lt_one.trans_le hi.1
  have hb := ha.trans hi.2.1
  have hl := (prefix_shift h c hb 1).sub (prefix_shift h c ha 0)
  have hu := (prefix_shift h c hb 0).sub (prefix_shift h c ha 1)
  simp only [sub_zero, ← mul_sub] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    have hs : unitaryRayPrefix c (b*X-1) ⊆ unitaryRayBox q c I X ∪ unitaryRayPrefix c (a*X) := by
      intro J hJ
      obtain ⟨hj,hc⟩ := Finset.mem_filter.mp hJ
      by_cases he : idealNorm J ≤ a*X
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_normWindow _ _ _).mpr he,hc⟩)
      refine Finset.mem_union_left _ ((unitary_mem_ray_box (unitary_interval_subset hi) hX).mpr
        ⟨hc,hi.2.2.2.1 ⟨(lt_div_iff₀ hX).mpr (lt_of_not_ge he),(div_lt_iff₀ hX).mpr ?_⟩⟩)
      exact ((mem_normWindow _ _ _).mp hj).trans_lt (sub_lt_self _ zero_lt_one)
    have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hX.le
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hc)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    have hs : unitaryRayBox q c I X ∪ unitaryRayPrefix c (a*X-1) ⊆ unitaryRayPrefix c (b*X) := by
      intro J hJ
      rcases Finset.mem_union.mp hJ with hm|hm
      · obtain ⟨hc,hj⟩ := (unitary_mem_ray_box (unitary_interval_subset hi) hX).mp hm
        exact Finset.mem_filter.mpr ⟨(mem_normWindow _ _ _).mpr
          ((div_le_iff₀ hX).mp (hi.2.2.2.2 hj).2),hc⟩
      · obtain ⟨hj,hc⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨(mem_normWindow _ _ _).mpr
          (((mem_normWindow _ _ _).mp hj).trans ((sub_le_self _ zero_le_one).trans
            (mul_le_mul_of_nonneg_right hi.2.1.le hX.le))),hc⟩
    have hd : Disjoint (unitaryRayBox q c I X) (unitaryRayPrefix c (a*X-1)) := by
      refine Finset.disjoint_left.mpr fun J hj hk => ?_
      have he := (unitary_mem_ray_box (unitary_interval_subset hi) hX).mp hj
      have ha' := (le_div_iff₀ hX).mp (hi.2.2.2.2 he.2).1
      have hb' := (mem_normWindow _ _ _).mp (Finset.mem_filter.mp hk).1
      linarith
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd] at hc
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hX.le
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hc)

theorem unitary_interval_uniform (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q)
    (hi : UnitaryInterval I a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ c : NarrowClass q,
      |((unitaryRayBox q c I X).card : ℝ) / X - unitaryRayDensity q * (b-a)| < ε := by
  apply Filter.eventually_all.mpr
  intro c
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (unitary_ray_interval h hi c)) ε he

end Manin
