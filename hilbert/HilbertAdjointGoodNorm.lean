import HilbertSatakeRecurrence
import Mathlib.Analysis.SpecificLimits.Normed

/-! §29, v1 lines 6730–6749. Put r = q⁻¹. The two first-order shifts
below never divide by the difference of Satake parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset

theorem adjoint_good_series (α β r : ℂ) (ha : ‖α‖ = 1) (hm : α * β = 1)
    (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => satakeSum α β n ^ 2 * r ^ n)
      ((1 + r) / ((1 - α^2*r) * (1-r) * (1 - β^2*r))) := by
  have hb : ‖β‖ = 1 := by simpa [norm_mul,ha] using congrArg norm hm
  have hs (n : ℕ) : ‖satakeSum α β n‖ ≤ (n:ℝ)+1 := by
    unfold satakeSum
    refine (norm_sum_le _ _).trans ?_
    simp [norm_mul,norm_pow,ha,hb]
  have h : ‖(‖r‖ : ℝ)‖ < 1 := by simpa using hr
  have H : Summable (fun n : ℕ => ((n:ℝ)+1)^2 * ‖r‖^n) := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one 2 h).add
      (((summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 2).add
        (summable_geometric_of_lt_one (norm_nonneg r) hr))).congr ?_
    intro n
    ring
  let X := fun n : ℕ => satakeSum α β n ^ 2 * r ^ n
  let T := fun n : ℕ => β ^ n * satakeSum α β n * r ^ n
  have HX : Summable X := by
    refine Summable.of_norm_bounded _ H fun n => ?_
    simp only [X,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs n) 2) (by positivity)
  have HT : Summable T := by
    refine Summable.of_norm_bounded _ H fun n => ?_
    simp only [T,norm_mul,norm_pow,hb,one_pow,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (hs n).trans (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hB : ‖β^2*r‖ < 1 := by simpa [norm_mul,norm_pow,hb] using hr
  have hA : ‖α^2*r‖ < 1 := by simpa [norm_mul,norm_pow,ha] using hr
  have hg := hasSum_geometric_of_norm_lt_one hB
  have g := (hasSum_nat_add_iff' 1).mpr hg
  have t := (hasSum_nat_add_iff' 1).mpr HT.hasSum
  have x := (hasSum_nat_add_iff' 1).mpr HX.hasSum
  simp only [sum_range_one,show T 0 = 1 by simp [T,satakeSum],
    show X 0 = 1 by simp [X,satakeSum],pow_zero] at g t x
  have et : (∑' n, T n) - 1 = r * (∑' n, T n) + ((1-β^2*r)⁻¹ - 1) := by
    refine t.unique (((HT.hasSum.mul_left r).add g).congr_fun ?_)
    intro n
    simp only [T,satake_step,pow_succ,mul_pow,← pow_mul, mul_comm 2 n, pow_mul β n 2]
    linear_combination (β^n * satakeSum α β n * r^n * r) * hm
  have ex : (∑' n, X n) - 1 = α^2*r * (∑' n, X n) +
      2*r * (∑' n, T n) + ((1-β^2*r)⁻¹ - 1) := by
    refine x.unique ((((HX.hasSum.mul_left (α^2*r)).add (HT.hasSum.mul_left (2*r))).add g).congr_fun ?_)
    intro n
    simp only [X,T,satake_step,pow_succ,mul_pow,← pow_mul, mul_comm 2 n, pow_mul β n 2]
    linear_combination (2 * β^n * satakeSum α β n * r^n * r) * hm
  have hu {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr (by
    intro e
    rw [← e,norm_one] at hz
    exact lt_irrefl _ hz)
  convert HX.hasSum using 1
  symm
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hu hA) (hu hr)) (hu hB))]
  linear_combination (1-r)*(1-β^2*r)*ex + 2*r*(1-β^2*r)*et +
    (1+r) * mul_inv_cancel₀ (hu hB)

end QuadraticTwists.Hilbert.Hecke
