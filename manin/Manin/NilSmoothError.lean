import Manin.NilSmoothMove
import Manin.NilJoint

/-! End of §6. Variation of the smoothed sum on one fixed enlarged
window. There is no moving boundary term for the continuous weight. -/

namespace Manin
open Filter Topology Set

theorem nil_smooth_product {x y z w : ℂ} {C M η : ℝ} (hc : ‖y‖ ≤ C)
    (hm : ‖z‖ ≤ M) (ha : ‖x - y‖ ≤ η) (hb : ‖z - w‖ ≤ η) :
    ‖x * z - y * w‖ ≤ (M + C) * η := by
  rw [show x * z - y * w = (x-y) * z + y * (z-w) by ring, add_mul, mul_comm M]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul ha hm (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hc hb (norm_nonneg _) ((norm_nonneg _).trans hc))

variable {G A V : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} {act : G × A → A} {φ : A → ℂ} {ψ : V → ℂ}
    {W : ℝ → ℂ} {R : ℝ}
    (H : GroupHeight D κ u ξ) (hw : WindowSupport D) (h5 : Formula5 D)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hW : ContinuousOn W (Ioi 0)) (hk : HasCompactSupport (fun x : Ioi (0:ℝ) => W x))
    (hR : 0 < R) (hc : ∀ z > R, W (Real.exp z) = 0)

include H hw ha h1 he hφ hψ hW hk hR hc in
theorem nil_smooth_variation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 (1:G), ∀ x ∈ D.window (Real.exp (R+1) * p.1),
      ‖φ (ξ ((x:G)*p.2)) * ψ ((Real.log p.1)⁻¹ • u ((x:G)*p.2)) *
        W (Real.exp (κ (u ((x:G)*p.2))) / p.1) -
        φ (D.adelic x) * ψ ((Real.log p.1)⁻¹ • D.multiheight x) * W (D.height x / p.1)‖ ≤ ε := by
  have hL : 0 < R+1 := by positivity
  obtain ⟨C,hC,hbd⟩ := nil_angular_bound hw hφ hψ hL
  obtain ⟨M,hM⟩ := (compact_nil_exp hk).exists_bound_of_continuous (continuous_nil_exp hW)
  have hm := (norm_nonneg _).trans (hM 0)
  let η := ε / (M + C + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_fst.eventually hbd, nil_angular_variation H hw ha h1 he hφ hψ hL η hη,
    tendsto_snd.eventually (nil_smooth_move H hW hk hR hc η hη)] with p hp hb hv hm' x hx
  have hz : ‖W (Real.exp (κ (u ((x:G)*p.2))) / p.1)‖ ≤ M := by
    simpa only [Function.comp_apply, Real.exp_sub, Real.exp_log hp] using
      hM (κ (u ((x:G)*p.2)) - Real.log p.1)
  refine (nil_smooth_product (hb x hx) hz (hv x hx) (hm' p.1 hp x)).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity : M+C+1 ≠ 0)

include H hw h5 ha h1 he hφ hψ hW hk hR hc in
theorem nil_smooth_error :
    Tendsto (fun p : ℝ × G => nilSmooth (nilShift D κ u ξ H p.2) φ ψ W R p.1 -
      nilSmooth D φ ψ W R p.1) (atTop ×ˢ 𝓝 (1:G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := |D.alpha * D.beta * D.tau * Real.exp (R+1)| + 1
  have hK : 0 < K := by unfold K; positivity
  have hB := (normalizedCount_mul_of_formula5 h5 (Real.exp_pos (R+1))).eventually
    (gt_mem_nhds (show D.alpha * D.beta * D.tau * Real.exp (R+1) < K from
      (le_abs_self _).trans_lt (lt_add_one _)))
  have hη := div_pos hε hK
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (1:ℝ)),
    tendsto_fst.eventually hB, tendsto_snd.eventually (nilShift_window_sandwich H zero_lt_one),
    nil_smooth_variation H hw ha h1 he hφ hψ hW hk hR hc _ hη] with p hp hcount hws hv
  have hpos := zero_lt_one.trans hp
  let s := D.window (Real.exp (R+1) * p.1)
  have hs : (nilShift D κ u ξ H p.2).window (p.1 * Real.exp R) ⊆ s := by
    unfold s
    rw [Real.exp_add, show Real.exp R * Real.exp 1 * p.1 = Real.exp 1 * (p.1 * Real.exp R) by ring]
    exact (hws _).2
  have ht : D.window (p.1 * Real.exp R) ⊆ s := by
    intro x hx
    unfold s
    rw [D.mem_window] at hx ⊢
    rw [mul_comm p.1] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)) hpos.le)
  rw [dist_zero_right, nil_smooth_superset _ φ ψ hpos hc hs, nil_smooth_superset _ φ ψ hpos hc ht,
    nilShift_b, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos _ hp), ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (nil_sum_bound hη.le (Finset.Subset.refl s) hv) (scale_pos _ hp).le) ?_
  rw [mul_div_right_comm]
  exact (mul_lt_mul_of_pos_right hcount hη).trans_eq (mul_div_cancel₀ _ hK.ne')

end Manin
