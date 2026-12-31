import Manin.BigScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem 10.1, Step 1. Bound a smaller ball uniformly, even when
its radius falls below the range of the volume asymptotic. -/
namespace Manin
open Filter Topology

variable {a L m : ℝ} {b : ℕ} {V : ℝ → ℝ}
    (ha : 0 ≤ a) (hL : 0 < L) (hm : 0 < m)
    (hmn : Monotone V) (hz : ∀ R, R < m → V R = 0)
    (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L))

include ha hL hm hmn hz hV in
theorem big_volume_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ B : ℝ, 1 ≤ Real.log B → ∀ R, 0 < R → R ≤ B →
      V R ≤ M * (R^a * Real.log B ^ (b-1)) := by
  have h := ((eventually_gt_atTop (1 : ℝ)).and
    (hV.eventually (gt_mem_nhds (lt_add_one L))))
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let M := max (L+1) (V T / m ^ a)
  have hM : 0 < M := (add_pos hL zero_lt_one).trans_le (le_max_left _ _)
  refine ⟨M,hM,fun B hB R hR hRB => ?_⟩
  have hp := Real.rpow_pos_of_pos hR a
  have hu : 1 ≤ Real.log B ^ (b-1) := one_le_pow₀ hB
  rcases le_total T R with ht|ht
  · obtain ⟨hr,hv⟩ := hT R ht
    have hw : V R ≤ M * bigScale a b R :=
      (div_le_iff₀ (big_scale_pos a b hr)).mp (hv.le.trans (le_max_left _ _))
    exact hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_pos hr).le (Real.log_le_log hR hRB) _) hp.le) hM.le)
  · by_cases h : R < m
    · rw [hz R h]
      exact mul_nonneg hM.le (mul_nonneg hp.le (zero_le_one.trans hu))
    have hv : V T ≤ M * m ^ a :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hm a)).mp (le_max_right _ _)
    exact (hmn ht).trans (hv.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hm.le (le_of_not_gt h) ha).trans (le_mul_of_one_le_right hp.le hu))
      hM.le))

include ha hL hm hmn hz hV in
theorem big_volume_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ t : ℝ, 1 ≤ t →
      V (B/t) ≤ C * t^(-a) * V B := by
  obtain ⟨M,hM,h⟩ := big_volume_upper ha hL hm hmn hz hV
  have hh := half_pos hL
  let C := M / (L/2)
  have hC : 0 < C := div_pos hM hh
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hV.eventually (lt_mem_nhds (half_lt_self hL))] with B hB hl hv t ht
  have ht' := zero_lt_one.trans_le ht
  have hb := zero_lt_one.trans hB
  have he := (le_div_iff₀ (big_scale_pos a b hB)).mp hv.le
  refine (h B hl (B/t) (div_pos hb ht') (div_le_self hb.le ht)).trans ?_
  calc
    M * ((B/t)^a * Real.log B ^ (b-1)) =
        C * t^(-a) * (L/2 * bigScale a b B) := by
      rw [Real.div_rpow hb.le ht'.le,Real.rpow_neg ht'.le,bigScale,
        show M = C * (L/2) from (div_mul_cancel₀ _ hh.ne').symm,div_eq_mul_inv (B^a)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_pos hC (Real.rpow_pos_of_pos ht' _)).le

end Manin
