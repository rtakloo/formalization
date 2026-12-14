import QuadraticTwists.TiltProduct
import QuadraticTwists.TiltMarkov

/-! # Polynomial amplification of the finite Euler product -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Real Finset

theorem tilted_average {n d : ℕ} (μ : Law n) (f s : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : 0 < d) :
    μ.avg (fun i => (amp d (s i))^2 * f i) ≤
      μ.avg (fun i => exp (2*s i) * f i) +
        exp (-4*(d:ℝ))*μ.avg (fun i => exp ((-2)*s i) * f i) := by
  rw [Law.avg,Law.avg,Law.avg,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (amp_le hd (s i)) (hf i)) (μ.nonneg i)).trans_eq (by ring)

/-- Use the saving in degree at least 4R to pay for the opposite sign.
The same bound works at every Fourier frequency. -/
theorem euler_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ E : ℝ, 0 < E ∧ ∀ (B : Box), B.X ≤ K B.J → ∀ (M : Model (K B.J))
      (Y t R : ℝ) (d : ℕ), 1 ≤ R → 0 < d → 4*R ≤ (d:ℝ) →
      (∑ p ∈ B.support, 1/(p:ℝ)) ≤ R+A →
      (∑ p ∈ B.support \ small B Y, 1/(p:ℝ)) ≤ t*R+2*A →
      ∀ u : ℝ, M.μ.avg (fun i => (amp d (primeSum B Y (M.l i)))^2 *
        ‖euler B u (M.l i)‖^2) ≤ E * exp ((3+2*t)*R) := by
  obtain ⟨C,hC,hh⟩ := product_bound
  refine ⟨2*(C*exp (15*A)),by positivity,?_⟩
  intro B hx M Y t R d hr hd hd' hs hu u
  have pos := hh B hx M u Y 2 (by norm_num)
  have neg := hh B hx M u Y (-2) (by norm_num)
  rw [if_pos rfl] at pos
  rw [if_neg (by norm_num : (-2:ℝ) ≠ 2)] at neg
  refine (tilted_average M.μ (fun i => ‖euler B u (M.l i)‖^2)
    (fun i => primeSum B Y (M.l i)) (fun _ => sq_nonneg _) hd).trans ?_
  refine (add_le_add pos (mul_le_mul_of_nonneg_left neg (exp_pos _).le)).trans ?_
  rw [mul_assoc 2,mul_assoc C,← exp_add,mul_left_comm (exp _) C,← exp_add,two_mul (C * exp (15*A + (3+2*t)*R))]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le

end QuadraticTwists.Typical
