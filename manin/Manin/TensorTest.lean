import Manin.TensorLimit
import Manin.TensorError

/-! §3, Lemma 3.3, Step 3. From one-dimensional limits to the limit of
the ideal series on an arbitrary compactly supported continuous test. -/

namespace Manin

open MeasureTheory Filter Set Topology Metric
open scoped BoundedContinuousFunction

variable {I : Type*} [Fintype I] {α : I → Type*} {L : ∀ j, α j → ℝ} {w : ∀ j, α j → ℂ}
    {ρ : I → ℂ} {F : (I → ℝ) → ℂ}

theorem tendsto_tensor_test (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hb : ∀ j, IntervalBound (L j) (w j))
    (ha : ∀ j (ψ : ℝ → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ => ∑' i, w j i * ψ (L j i - t)) atTop (𝓝 (ρ j * ∫ s, ψ s)))
    (hc : Continuous F) (hk : HasCompactSupport F) :
    Tendsto (fun t : I → ℝ =>
      ∑' x : ∀ j, α j, (∏ j, w j (x j)) * F ((fun j => L j (x j)) - t))
      atTop (𝓝 ((∏ j, ρ j) * ∫ t, F t)) := by
  classical
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport F) from hk).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let R := |r|
  have hR : 0 ≤ R := abs_nonneg r
  have hp : 0 ≤ R+1 := by positivity
  have hs (x) (hx : R < ‖x‖) : F x = 0 := by
    by_contra hn
    exact (not_le.mpr hx) ((hr _ (subset_closure hn)).trans (le_abs_self _))
  have hs' (x) (hx : R+1 < ‖x‖) := hs x ((lt_add_one R).trans hx)
  obtain ⟨C,hC,hb'⟩ := tensor_error_bound hb (R+1)
  apply tendsto_of_uniform_approximation hC
    (show 0 ≤ ‖∏ j, ρ j‖ * volume.real (closedBall (0 : I → ℝ) (R+1)) from
      mul_nonneg (norm_nonneg _) measureReal_nonneg)
  intro δ hd
  obtain ⟨n,a,q,hq,hz,he⟩ := exists_tensor_approximation hc hR hs hd
  let G (x : I → ℝ) := ∑ u : I → Fin n, a u * ∏ j, q (u j) (x j)
  have hG : Continuous G := continuous_finset_sum _ fun u _ => continuous_const.mul
    (continuous_finset_prod _ fun j _ => (hq _).comp (continuous_apply j))
  have ht (x) (hx : R+1 < ‖x‖) : G x = 0 := by
    have hh := mt (pi_norm_le_iff_of_nonneg hp).mpr (not_le.mpr hx)
    push_neg at hh
    obtain ⟨j,hj⟩ := hh
    exact Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (hz _ _ hj.le))
  have hqk (i) : HasCompactSupport (q i) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (R+1))
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hz _ _ h.le))
  exact ⟨_,_,tendsto_tensor_linear_combination hf ha a (fun u j => q (u j))
    (fun _ _ => hq _) (fun _ _ => hqk _),hb' F G δ hd.le hs' ht he,
    tensor_integral_error _ hc hG hs' ht he⟩

theorem exists_tensor_limit (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hb : ∀ j, IntervalBound (L j) (w j))
    (ha : ∀ j (ψ : ℝ → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ => ∑' i, w j i * ψ (L j i - t)) atTop (𝓝 (ρ j * ∫ s, ψ s)))
    (hc : Continuous F) (hk : HasCompactSupport F) :
    ∃ D : (I → ℝ) →ᵇ ℂ,
      (∀ t, D t = ∑' x : ∀ j, α j, (∏ j, w j (x j)) * F ((fun j => L j (x j)) - t)) ∧
      Tendsto D atTop (𝓝 ((∏ j, ρ j) * ∫ t, F t)) := by
  obtain ⟨D,hD⟩ := exists_tensor_ideal_test hb hf hc hk
  exact ⟨D,hD,(tendsto_tensor_test hf hb ha hc hk).congr'
    (Eventually.of_forall fun t => (hD t).symm)⟩

end Manin
