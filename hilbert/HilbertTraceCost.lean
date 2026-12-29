import HilbertPrimeRanges

/-! §28. Explicit estimates for the error of the first trace in §24.
Specializing its epsilon to 1/4 suffices for an o(1) error. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
variable {P : Type} [Fintype P]

theorem euler_cost {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) {M : ℝ}
    (hm : (∑ j, 1/p j) ≤ M) :
    0 ≤ cap p * divCap p ∧ cap p * divCap p ≤ exp (6*M) := by
  have h (j : P) : 0 < p j-1 := by linarith [hp j]
  have h' (j : P) : 0 < p j := by linarith [hp j]
  unfold cap divCap
  rw [← prod_mul_distrib]
  constructor
  · exact prod_nonneg fun j _ => by have := h j; have := h' j; positivity
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 6)))
  rw [mul_sum, exp_sum]
  apply prod_le_prod (fun j _ => by have := h j; have := h' j; positivity)
  intro j _
  have he : 2/(p j-1) ≤ 4/p j := by
    rw [div_le_div_iff₀ (h j) (h' j)]
    linarith [hp j]
  rw [show 6*(1/p j) = 4/p j + 2/p j by ring,exp_add]
  apply mul_le_mul _ _ (by have := h' j; positivity) (exp_pos _).le
  · linarith [add_one_le_exp (4/p j)]
  · linarith [add_one_le_exp (2/p j)]

theorem amplifier_cost {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) (r : Finset P)
    {Y M : ℝ} {J : ℕ} (hy : 4 ≤ Y) (hr : ∀ j ∈ r, p j ≤ Y)
    (hm : (∑ j, 1/p j) ≤ M) (hj : 0 < (J:ℝ)) (hJ : 4*M ≤ J) :
    1+(2/J)*∑ j ∈ r, |1/√(p j)| ≤ Y := by
  have hs : 2 ≤ √Y := by nlinarith [sq_sqrt (by linarith : 0 ≤ Y),sqrt_nonneg Y]
  have he := mul_le_mul_of_nonneg_left (short_sum hp r hr hm)
    (by positivity : 0 ≤ 2/(J:ℝ))
  have hc : 2/(J:ℝ)*M ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hj]
    linarith
  rw [mul_left_comm] at he
  nlinarith [mul_le_mul_of_nonneg_left hc (sqrt_nonneg Y),sq_sqrt (by linarith : 0 ≤ Y)]

theorem trace_uniform {K m D : ℝ} (hk : 1 ≤ K) (hm : 0 ≤ m) (hmk : m ≤ K)
    (hd : 0 ≤ D) :
    D * K^(-3+1/4:ℝ) * m^(3/2+1/4:ℝ) ≤ D/K := by
  have hk' : 0 < K := by linarith
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hm hmk (by norm_num : (0:ℝ) ≤ 3/2+1/4)) (by positivity :
      0 ≤ D * K^(-3+1/4:ℝ))).trans_eq ?_
  rw [mul_assoc,← rpow_add hk',show (-3+1/4:ℝ)+(3/2+1/4) = -1 by norm_num,
    rpow_neg_one,div_eq_mul_inv]

end QuadraticTwists.Hilbert.Hecke
