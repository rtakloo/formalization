import QuadraticTwists.MixedEntry
import Mathlib.Analysis.PSeries

/-! # Uniform product bound for the local replacement errors in §12 -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Finset Real

def charge (p : ℝ) := 1 + 144 * (1000/p^2) * (1+log p)

theorem charge_ge_one {p : ℝ} (hp : 1 ≤ p) : 1 ≤ charge p := by
  have hl := Real.log_nonneg hp
  exact le_add_of_nonneg_right (by positivity)

/-- Applying log u ≤ u − 1 at u = √p gives a summable majorant for
the logarithm of the local error factor. -/
theorem charge_le_exp {p : ℝ} (hp : 0 < p) :
    charge p ≤ exp (288000 * (1 / p^(3/2:ℝ))) := by
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
  rw [Real.log_sqrt hp.le] at hl
  have he : p^(3/2:ℝ) = p * √p := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [charge,add_comm 1,he]
  apply add_le_add_right
  calc
    _ ≤ 144 * (1000/p^2) * (2*√p) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    _ = _ := by
      have hs := Real.sq_sqrt hp.le
      have hf := Real.sqrt_pos_of_pos hp
      field_simp
      nlinarith only [hs]

theorem budget_bound : ∃ B : ℝ, 0 < B ∧ ∀ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, charge p) ≤ B := by
  refine ⟨exp (288000 * ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ)),Real.exp_pos _,?_⟩
  intro S hS
  have h₁ (p : ℕ) (hp : p ∈ S) : (1:ℝ) ≤ p := by exact_mod_cast (hS p hp).pos
  refine (Finset.prod_le_prod (fun p hp => zero_le_one.trans (charge_ge_one (h₁ p hp)))
    (fun p hp => charge_le_exp (zero_lt_one.trans_le (h₁ p hp)))).trans ?_
  rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum _
      (fun _ _ => by positivity)) (by norm_num)

end QuadraticTwists.MixedSeries
