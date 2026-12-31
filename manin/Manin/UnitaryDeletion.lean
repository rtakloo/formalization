import Manin.UnitarySlots
import Mathlib.Algebra.BigOperators.Intervals

/-! §33. The logarithmic cost of all marks at least h rounds later.
The geometric estimate holds for every last round, including empty tails. -/

namespace Manin

open Filter Topology Real Finset

private theorem deletion_exp_sum {r s : ℝ} (hr : 1 < r) (hs : 0 ≤ s)
    (hg : log 2 ≤ 0.9 * (r - 1) * s) (n m : ℕ) :
    (∑ j ∈ Ico n m, exp (-(0.9 * (s * r ^ j)))) ≤ 2 * exp (-(0.9 * (s * r ^ n))) := by
  by_cases hnm : n ≤ m
  · let f := fun j : ℕ => exp (-(0.9 * (s * r ^ j)))
    have hd (j : ℕ) : 2 * f (j + 1) ≤ f j := by
      have hx := hg.trans (le_mul_of_one_le_right
        (show 0 ≤ 0.9 * (r - 1) * s from mul_nonneg
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le)) hs) (one_le_pow₀ hr.le (n := j)))
      calc
        _ = exp (log 2 + -(0.9 * (s * r ^ (j + 1)))) := by rw [exp_add, exp_log zero_lt_two]
        _ ≤ f j := by
          apply exp_le_exp.mpr
          rw [pow_succ]
          linarith only [hx]
    calc
      _ ≤ ∑ j ∈ Ico n m, (-2 * f (j + 1) - -2 * f j) := by
        refine sum_le_sum fun j _ => ?_
        change f j ≤ _
        linarith only [hd j]
      _ = -2 * f m - -2 * f n := sum_Ico_sub (fun j => -2 * f j) hnm
      _ ≤ _ := by
        change _ ≤ 2 * f n
        have h : 0 < f m := exp_pos _
        linarith only [h]
  · rw [Ico_eq_empty_of_le (le_of_not_ge hnm), sum_empty]
    positivity

variable {ι : Type} [Fintype ι] {r : ℝ}

theorem unitary_deletion_bound (hr : 1 < r) (h : ℕ) (P : Set ℕ) (a b : ι → ℝ)
    (ha : ∀ i, 9/10 ≤ a i) :
    ∀ᶠ s : ℝ in atTop, ∀ (m k : ℕ) (L : ℝ), 0 < L → ∀ p : ℕ → ι → ℕ,
      (∀ j < m, ∀ i, p j i ∈ unitarySlot P L (a i) (b i) (s * r ^ j)) →
      (∑ j ∈ Ico (k + h) m, ∑ i, log (p j i : ℝ)) ≤
        2 * (Fintype.card ι : ℝ) * L * exp (-(0.9 * r ^ h * (s * r ^ k))) := by
  have ht : Tendsto (fun s : ℝ => 0.9 * (r - 1) * s) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (by norm_num) (sub_pos.mpr hr))
  filter_upwards [ht.eventually (eventually_ge_atTop (log 2)), eventually_ge_atTop (0 : ℝ)]
    with s hg hs
  intro m k L hL p hp
  have hr' := zero_lt_one.trans hr
  calc
    _ ≤ ∑ j ∈ Ico (k + h) m,
        (Fintype.card ι : ℝ) * L * exp (-(0.9 * (s * r ^ j))) := by
      refine sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∑ _i : ι, L * exp (-(0.9 * (s * r ^ j))) := by
          refine sum_le_sum fun i _ => ?_
          apply le_trans (unitary_slot_bounds (hp j (mem_Ico.mp hj).2 i)).2.2.le
          apply mul_le_mul_of_nonneg_left _ hL.le
          apply exp_le_exp.mpr
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_right (by norm_num; exact ha i) (by positivity)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ (Fintype.card ι : ℝ) * L * (2 * exp (-(0.9 * (s * r ^ (k + h))))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (deletion_exp_sum hr hs hg _ _) (by positivity)
    _ = _ := by
      rw [pow_add, show 0.9 * (s * (r ^ k * r ^ h)) = 0.9 * r ^ h * (s * r ^ k) by ring]
      ring

theorem unitary_deletion_small (hr : 1 < r) {h : ℕ} (hh : r < 0.9 * r ^ h)
    {ε : ℝ} (he : 0 < ε) (P : Set ℕ) (a b : ι → ℝ) (ha : ∀ i, 9/10 ≤ a i) :
    ∀ᶠ s : ℝ in atTop, ∀ (m k : ℕ) (L : ℝ), 0 < L → ∀ p : ℕ → ι → ℕ,
      (∀ j < m, ∀ i, p j i ∈ unitarySlot P L (a i) (b i) (s * r ^ j)) →
      (∑ j ∈ Ico (k + h) m, ∑ i, log (p j i : ℝ)) <
        ε * (L * exp (-(s * r ^ (k + 1)))) := by
  let C := 2 * (Fintype.card ι : ℝ)
  let d := 0.9 * r ^ h - r
  have ht : Tendsto (fun x : ℝ => C * exp (-(d * x))) atTop (𝓝 0) := by
    have hd : 0 < d := sub_pos.mpr hh
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  filter_upwards [unitary_deletion_bound hr h P a b ha, eventually_ge_atTop T,
    eventually_ge_atTop (0 : ℝ)] with s hb hs hs'
  intro m k L hL p hp
  apply lt_of_le_of_lt (hb m k L hL p hp)
  have hsk := hs.trans (le_mul_of_one_le_right hs' (one_le_pow₀ hr.le (n := k)))
  have heq : -(0.9 * r ^ h * (s * r ^ k)) = -(d * (s * r ^ k)) + -(s * r ^ (k + 1)) := by
    unfold d
    rw [pow_succ]
    ring
  change C * L * _ < _
  rw [heq, exp_add, mul_mul_mul_comm]
  exact mul_lt_mul_of_pos_right (hT _ hsk) (mul_pos hL (exp_pos _))

end Manin
