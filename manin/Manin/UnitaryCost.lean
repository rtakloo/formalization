import Manin.UnitaryBlocks
import Mathlib.Order.Interval.Finset.Nat

/-! §33. A single bound for all stages of the list construction.
Here q and R are logarithms, and U bounds the log cost per block. -/

namespace Manin
open Real Filter Topology

private theorem cost_power {N b i : ℕ} (hi : i ∈ Finset.Ioc b N)
    {T : ℝ} (ht : 1 ≤ T) :
    T * (1 + T) ^ (i - b - 1) ≤ 2 ^ N * T ^ N := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
  have hp : 0 ≤ T := zero_le_one.trans ht
  calc
    _ ≤ (1 + T) * (1 + T) ^ (i - b - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 + T) ^ (i - b - 1 + 1) := (pow_succ' _ _).symm
    _ ≤ (1 + T) ^ N := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ (2 * T) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := mul_pow _ _ _

theorem unitary_cost (N : ℕ) (C : ℝ) (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      let T := (⌈exp (6 * unitaryBlockWidth N * s)⌉₊ : ℝ)
      let g := exp (-20 * ((N : ℝ) + 1) * unitaryBlockWidth N * s)
      ∀ (b : ℕ) (q R : ℝ) (U : ℕ → ℝ), 0 ≤ q → 0 < R → q ≤ g * R →
        (∀ i ∈ Finset.Ioc b N, U i ≤ C * g * R) →
        q + T * (∑ i ∈ Finset.Ioc b N, (1 + T) ^ (i - b - 1) * U i) ≤ ε * R := by
  have ht := (unitary_block_decay N).const_mul (1 + (N : ℝ) * 2 ^ N * C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he), eventually_ge_atTop (0 : ℝ)] with s hs hs'
  intro T g b q R U _hq hr hq' hu
  have hg : 0 < g := exp_pos _
  have hγ := unitary_gamma_pos N
  have hT : 1 ≤ T := (one_le_exp_iff.mpr (by positivity :
    0 ≤ 6 * unitaryBlockWidth N * s)).trans (Nat.le_ceil _)
  have hp : 0 ≤ T := zero_le_one.trans hT
  have hm : T * (∑ i ∈ Finset.Ioc b N, (1 + T) ^ (i - b - 1) * U i) ≤
      N * (2 ^ N * T ^ N * (C * g * R)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc b N, 2 ^ N * T ^ N * (C * g * R) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hu i hi) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (cost_power hi hT) (by positivity))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have he' : (1 + (N : ℝ) * 2 ^ N * C) * ((1 + T ^ N) * g) < ε := hs
  refine (add_le_add hq' hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_right he'.le hr.le))
  have h1 : 0 ≤ T^N * g * R := by positivity
  have h2 : 0 ≤ (N : ℝ) * 2^N * C * g * R := by positivity
  linarith only [h1, h2]

end Manin
