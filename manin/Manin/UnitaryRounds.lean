import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! §33. Bounds uniform in the number of rounds, including the total
logarithmic cost of two divisions in each slot. -/

namespace Manin

open Filter Topology Real Finset

theorem unitary_round_reciprocal_bound {r s : ℝ} (hr : 1 < r) (hs : 0 < s) (m : ℕ) :
    (∑ k ∈ range m, 1 / (s * r ^ k)) ≤ s⁻¹ * (1 - r⁻¹)⁻¹ := by
  have hp : 0 < r := zero_lt_one.trans hr
  have h₁ := (inv_pos.mpr hp).le
  have h₂ := inv_lt_one_of_one_lt₀ hr
  calc
    _ = s⁻¹ * ∑ k ∈ range m, (r⁻¹) ^ k := by
      rw [Finset.mul_sum]
      simp only [one_div, mul_inv, inv_pow]
    _ ≤ _ := by
      rw [← tsum_geometric_of_lt_one h₁ h₂]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one h₁ h₂).sum_le_tsum _ (fun _ _ => by positivity))
        (inv_pos.mpr hs).le

theorem unitary_round_reciprocal {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ m : ℕ, (∑ k ∈ range m, 1 / (s * r ^ k)) < ε := by
  have ht : Tendsto (fun s : ℝ => s⁻¹ * (1 - r⁻¹)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (1 - r⁻¹)⁻¹
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with s hs he
  exact fun m => (unitary_round_reciprocal_bound hr hs m).trans_lt he

theorem unitary_round_exp {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ m : ℕ, (∑ k ∈ range m, exp (-0.9 * s * r ^ k)) < ε := by
  have ht : Tendsto (fun s : ℝ => 0.9 * s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (unitary_round_reciprocal hr hε)] with s hs he
  intro m
  apply lt_of_le_of_lt _ (he m)
  refine sum_le_sum fun k _ => ?_
  have hp : 0 < r := zero_lt_one.trans hr
  rw [neg_mul, neg_mul, exp_neg, one_div]
  exact inv_anti₀ (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _))

/-- A pair of prime choices for every slot and round. Only their log upper
bound is used, so the two choices may coincide. -/
theorem unitary_round_log_loss {ι : Type} [Fintype ι] {r s L : ℝ} (m : ℕ)
    (p : ℕ → ι → Fin 2 → ℕ)
    (hp : ∀ k < m, ∀ i d, log (p k i d : ℝ) ≤ L * exp (-0.9 * s * r ^ k)) :
    (∑ k ∈ range m, ∑ i, ∑ d, log (p k i d : ℝ)) ≤
      2 * (Fintype.card ι : ℝ) * L * ∑ k ∈ range m, exp (-0.9 * s * r ^ k) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  calc
    _ ≤ ∑ _i : ι, ∑ _d : Fin 2, L * exp (-0.9 * s * r ^ k) :=
      sum_le_sum fun i _ => sum_le_sum fun d _ => hp k (mem_range.mp hk) i d
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem unitary_round_log_loss_small (ι : Type) [Fintype ι] {r ε : ℝ} (hr : 1 < r)
    (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L : ℝ), 0 < L →
      ∀ p : ℕ → ι → Fin 2 → ℕ,
        (∀ k < m, ∀ i d, log (p k i d : ℝ) ≤ L * exp (-0.9 * s * r ^ k)) →
        (∑ k ∈ range m, ∑ i, ∑ d, log (p k i d : ℝ)) < ε * L := by
  let C := 2 * (Fintype.card ι : ℝ)
  have hc : 0 < C + 1 := by unfold C; positivity
  filter_upwards [unitary_round_exp hr (div_pos hε hc)] with s hs
  intro m L hL p hp
  apply lt_of_le_of_lt (unitary_round_log_loss m p hp)
  let y := ∑ k ∈ range m, exp (-0.9 * s * r ^ k)
  have hy : 0 ≤ y := sum_nonneg fun _ _ => (exp_pos _).le
  have he : y * (C + 1) < ε := (lt_div_iff₀ hc).mp (hs m)
  have hy' : y * C < ε := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hy) he
  change C * L * y < ε * L
  rw [mul_comm _ y, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hy' hL

end Manin
