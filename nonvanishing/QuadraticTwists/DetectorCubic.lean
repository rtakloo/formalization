import QuadraticTwists.Pair

/-! # The combined cubic bound (14.4) from the four component estimates -/
noncomputable section
namespace QuadraticTwists
open Finset

theorem cube_five (p q u v : ℝ) :
    |2+p+q+u+v|^3 ≤ 25 * (10 + |p|^4 + |q|^4 + |u|^3 + |v|^3) := by
  have h (a b : ℝ) : |a+b| ≤ |a|+|b| := abs_add_le _ _
  have ht : |2+p+q+u+v| ≤ 2+|p|+|q|+|u|+|v| := by
    linarith only [h 2 p,h (2+p) q,h (2+p+q) u,h (2+p+q+u) v,abs_of_pos (by norm_num : (0:ℝ)<2)]
  let z := (2+|p|+|q|+|u|+|v|)/5
  have hz : 0 ≤ z := by unfold z; positivity
  have tangent (x : ℝ) (hx : 0 ≤ x) : 3*z^2*x-2*z^3 ≤ x^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (x-z)) (add_nonneg hx (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz))]
  have hh : (2+|p|+|q|+|u|+|v|)^3 ≤ 25*(8+|p|^3+|q|^3+|u|^3+|v|^3) := by
    have e : 2+|p|+|q|+|u|+|v| = 5*z := by unfold z; ring
    rw [e]
    linarith only [congrArg (fun x => 3*z^2*x) e,tangent 2 (by norm_num),
      tangent _ (abs_nonneg p),tangent _ (abs_nonneg q),tangent _ (abs_nonneg u),tangent _ (abs_nonneg v)]
  have small (x : ℝ) : |x|^3 ≤ 1+|x|^4 := by
    rcases le_total |x| 1 with h₁|h₁
    · linarith [pow_le_pow_left₀ (abs_nonneg x) h₁ 3,show 0 ≤ |x|^4 by positivity]
    · linarith [pow_le_pow_right₀ h₁ (by decide : 3 ≤ 4)]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 3).trans (by linarith only [hh,small p,small q])

theorem Components.cubic {r : Row} (h : Components r 1.26 2.29) :
    r.law.moment 3 r.t ≤ 10^3 := by
  obtain ⟨_,_,p,q,u,v,ht,hp,hq,hu,hv⟩ := h
  have e : r.law.moment 3 r.t ≤ 25 * (10 * (∑ i, r.law.w i) + r.law.moment 4 p +
      r.law.moment 4 q + r.law.moment 3 u + r.law.moment 3 v) := by
    simp only [Law.moment,Law.avg,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [ht i]
    exact (mul_le_mul_of_nonneg_left (cube_five _ _ _ _) (r.law.nonneg i)).trans_eq (by ring)
  rw [r.law.total] at e
  linarith only [hp,hq,hu,hv,e]

end QuadraticTwists
