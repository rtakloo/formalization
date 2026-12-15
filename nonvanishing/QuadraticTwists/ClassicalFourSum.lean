import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the pointwise convolution error in Lemma 4.1 -/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real Finset

theorem quarter_step {x : ℝ} (hx : 1 ≤ x) :
    1 / x^(3/4:ℝ) ≤ 4 * (x^(1/4:ℝ) - (x-1)^(1/4:ℝ)) := by
  have hx' : 0 < x := by linarith
  have hy := sub_nonneg.mpr hx
  have hpow {a : ℝ} (ha : 0 ≤ a) : (a^(1/4:ℝ))^4 = a := by
    rw [← rpow_mul_natCast ha]
    norm_num
  rw [show x^(3/4:ℝ) = (x^(1/4:ℝ))^3 by rw [← rpow_mul_natCast hx'.le]; norm_num,
    div_le_iff₀ (by positivity)]
  let a := x^(1/4:ℝ)
  let b := (x-1)^(1/4:ℝ)
  have h : a^4-b^4 = 1 := by
    rw [hpow hx'.le,hpow hy]
    ring
  apply le_trans h.ge
  change a^4-b^4 ≤ 4*(a-b)*a^3
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  nlinarith only [show 0 ≤ (a-b)^2*(3*a^2+2*a*b+b^2) by positivity]

theorem reciprocal_sum {r : ℕ} (hr : 1 ≤ r) :
    (∑ x ∈ Ico 1 r, 1 / (x:ℝ)^(3/4:ℝ)) ≤ 4 * (r:ℝ)^(1/4:ℝ) := by
  suffices he : (∑ x ∈ Ico 1 r, 1 / (x:ℝ)^(3/4:ℝ)) ≤ 4 * ((r:ℝ)-1)^(1/4:ℝ) by
    exact he.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by exact sub_nonneg.mpr (by exact_mod_cast hr)) (by linarith) (by norm_num))
      (by norm_num))
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn,Nat.cast_succ,add_sub_cancel_right]
    linarith only [ih,quarter_step (x := (n:ℝ)) (by exact_mod_cast hn)]

theorem convolution_sum {r : ℕ} (hr : 1 ≤ r) :
    (∑ x ∈ Ico 1 r, 1 / ((x:ℝ) * ((r-x:ℕ):ℝ))^(3/4:ℝ)) ≤ 8 / √(r:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  let f (x : ℕ) := 1 / (x:ℝ)^(3/4:ℝ)
  have he : ∑ x ∈ Ico 1 r, f (r-x) = ∑ x ∈ Ico 1 r, f x := by
    rw [sum_Ico_reflect f 1 (by omega)]
    simp
  calc
    _ ≤ ∑ x ∈ Ico 1 r, (f x + f (r-x)) / (r:ℝ)^(3/4:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
      have hx' : 0 < (x:ℝ) := by exact_mod_cast h₁
      have hy : 0 < ((r-x:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt h₂)
      have h := Real.rpow_add_le_add_rpow hx'.le hy.le (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
      rw [← Nat.cast_add,Nat.add_sub_of_le h₂.le] at h
      unfold f
      rw [mul_rpow hx'.le hy.le]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (by simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm,add_comm] using
        mul_le_mul_of_nonneg_left h (show 0 ≤ (x:ℝ)^(3/4:ℝ) * ((r-x:ℕ):ℝ)^(3/4:ℝ) by positivity))
    _ = ((∑ x ∈ Ico 1 r, f x) + ∑ x ∈ Ico 1 r, f x) / (r:ℝ)^(3/4:ℝ) := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,he]
    _ ≤ (4*(r:ℝ)^(1/4:ℝ) + 4*(r:ℝ)^(1/4:ℝ))/(r:ℝ)^(3/4:ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (reciprocal_sum hr) (reciprocal_sum hr)) (by positivity)
    _ = _ := by
      rw [sqrt_eq_rpow,show (3/4:ℝ) = 1/4 + 1/2 by norm_num,rpow_add hp]
      field_simp
      ring

end QuadraticTwists.ClassicalFour
