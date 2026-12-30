import Manin.TensorBoxes
import Manin.AxisPartition

/-! §3. The variation and integral error constants depend only on the
fixed enlarged box, independently of the approximation tolerance. -/

namespace Manin

open MeasureTheory Filter Set Topology Metric

variable {I : Type*} [Fintype I] {α : I → Type*} {L : ∀ j, α j → ℝ} {w : ∀ j, α j → ℂ}
    {R : ℝ} {F G : (I → ℝ) → ℂ}

theorem tensor_error_bound (h : ∀ j, IntervalBound (L j) (w j)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F G : (I → ℝ) → ℂ) (δ : ℝ), 0 ≤ δ →
      (∀ x, R < ‖x‖ → F x = 0) → (∀ x, R < ‖x‖ → G x = 0) →
      (∀ x, ‖F x - G x‖ ≤ δ) → ∀ t : I → ℝ,
      ‖(∑' x : ∀ j, α j, (∏ j, w j (x j)) * F ((fun j => L j (x j)) - t)) -
        (∑' x : ∀ j, α j, (∏ j, w j (x j)) * G ((fun j => L j (x j)) - t))‖ ≤ δ * M := by
  obtain ⟨C,hC,hb⟩ := tensor_variation h (R+1)
  refine ⟨C,hC,fun F G δ hd hf hg he t => ?_⟩
  obtain ⟨S,hS,hv⟩ := hb t
  have hs (x : ∀ j, α j) (hx : x ∉ S) : R < ‖(fun j => L j (x j)) - t‖ := by
    by_contra! hn
    refine hx (hS x (fun j => ?_))
    have hj : ‖L j (x j) - t j‖ ≤ R :=
      (norm_le_pi_norm ((fun i => L i (x i)) - t) j).trans hn
    rw [Real.norm_eq_abs] at hj
    exact Ioo_subset_Ioc_self (abs_lt.mp (hj.trans_lt (lt_add_one _)))
  rw [tsum_eq_sum (s := S) (fun x hx => by rw [hf _ (hs x hx),mul_zero]),
    tsum_eq_sum (s := S) (fun x hx => by rw [hg _ (hs x hx),mul_zero]),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv hd))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← mul_sub,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

theorem tensor_integral_error (ρ : ℂ)
    (hf : Continuous F) (hg : Continuous G)
    (hs : ∀ x, R < ‖x‖ → F x = 0) (ht : ∀ x, R < ‖x‖ → G x = 0)
    {δ : ℝ} (he : ∀ x, ‖F x - G x‖ ≤ δ) :
    ‖ρ * (∫ x, F x) - ρ * (∫ x, G x)‖ ≤ δ * (‖ρ‖ * volume.real (closedBall (0 : I → ℝ) R)) := by
  have hk : IsCompact (closedBall (0 : I → ℝ) R) := isCompact_closedBall _ _
  have hF : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hk
    (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hs x h)))
  have hG : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact hk
    (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (ht x h)))
  rw [← mul_sub,norm_mul,← integral_sub (hf.integrable_of_hasCompactSupport hF)
    (hg.integrable_of_hasCompactSupport hG)]
  have hz (x) (hx : x ∉ closedBall (0 : I → ℝ) R) : F x - G x = 0 := by
    have hx' : R < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
    rw [hs x hx',ht x hx',sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => F x - G x) hk.measure_lt_top (fun x _ => he x)
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)

end Manin
