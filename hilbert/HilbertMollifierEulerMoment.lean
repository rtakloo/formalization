import HilbertMollifierMarkedEstimate

/-! §28, lines 6475–6483. The correcting Euler polynomial is
(1-T/p)(1+T/(p-1)). Uniform finite logarithmic moments suffice for
convolution with the truncated reciprocal sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def correctionRow (p : ℝ) (e : Fin 3) : ℝ :=
  if e = 0 then 1 else if e = 1 then 1/(p*(p-1)) else -(1/(p*(p-1)))

theorem correction_convolution {p : ℝ} (hp : 2 ≤ p) (r : ℕ) :
    (∑ e : Fin 3, if e.val ≤ r then correctionRow p e / p^(r-e.val) else 0) =
      if r = 0 then 1 else if r = 1 then 1/(p-1) else 0 := by
  have hp' : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  rw [Fin.sum_univ_three]
  match r with
  | 0 => norm_num [correctionRow]
  | 1 => norm_num [correctionRow]; field_simp; ring
  | n+2 =>
    have h : 2 ≤ n+2 := by omega
    norm_num [correctionRow,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,h,show n+2 ≠ 1 by omega,show 1 ≤ n+2 by omega, pow_succ]
    field_simp
    ring

def correctionCoeff (m : Places S X → Fin 3) :=
  ∏ j, correctionRow (normP j) (m j)

theorem correction_mass (S : Set (Ideal (𝓞 F))) (X : ℝ) :
    (∑ m : Places S X → Fin 3, correctionCoeff m) = 1 := by
  unfold correctionCoeff
  rw [← Fintype.prod_sum (fun j : Places S X => correctionRow (normP j))]
  exact prod_eq_one fun j _ => by rw [Fin.sum_univ_three]; norm_num [correctionRow,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

theorem correction_row_bound {p : ℝ} (hp : 2 ≤ p) :
    (∑ e : Fin 3, |correctionRow p e| * (1 + (e.val : ℝ) * log p)) ≤
      exp (14 * (log p / p^2)) := by
  have h : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  have hl : 1 / 2 ≤ log p := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at ht
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp,one_div p]
  have hu : 1 / (p*(p-1)) ≤ 2 / p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Fin.sum_univ_three]
  norm_num [correctionRow,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  rw [abs_of_pos (show 0 < (p-1)⁻¹*p⁻¹ by positivity)]
  refine le_trans ?_ (add_one_le_exp _)
  have hb := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2 + 3*log p by linarith)
  have he := mul_le_mul_of_nonneg_right (show 2*(2+3*log p) ≤ 14*log p by linarith)
    (show 0 ≤ (p^2)⁻¹ by positivity)
  simp only [div_eq_mul_inv,mul_inv_rev] at hb ⊢
  linarith only [hb,he]

theorem log_product_majorant {P : Type} (s : Finset P) (f : P → ℝ) (hf : ∀ j, 0 ≤ f j) :
    1 + ∑ j ∈ s, f j ≤ ∏ j ∈ s, (1 + f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj]
    have h := mul_nonneg (hf j) (sum_nonneg (s:=s) (fun i _ => hf i))
    nlinarith [mul_le_mul_of_nonneg_left ih (hf j)]

theorem correction_moment (S : Set (Ideal (𝓞 F))) {M : ℝ}
    (hx : 1 ≤ X) (hm : ∀ Y, 1 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    (∑ m : Places S X → Fin 3, |correctionCoeff m| *
      (1 + log (Ideal.absNorm (idealIndex (fun j => (m j).val)) : ℝ))) ≤
      exp (14 * (M+1)) := by
  have hp (j : Places S X) : 0 < normP j := by linarith [normP_lower j]
  have hl (j : Places S X) : 0 ≤ log (normP j) := log_nonneg (by linarith [normP_lower j])
  let f := fun (j : Places S X) (e : Fin 3) =>
    |correctionRow (normP j) e| * (1 + (e.val : ℝ) * log (normP j))
  calc
    _ ≤ ∑ m : Places S X → Fin 3, ∏ j, f j (m j) := by
      refine sum_le_sum fun m _ => ?_
      unfold f correctionCoeff
      rw [norm_index,size,log_prod _ _ (fun j _ => pow_ne_zero _ (hp j).ne'),
        prod_mul_distrib,← Finset.abs_prod]
      simp_rw [log_pow]
      exact mul_le_mul_of_nonneg_left (log_product_majorant _ _
        (fun j => mul_nonneg (Nat.cast_nonneg _) (hl j))) (abs_nonneg _)
    _ ≤ ∏ j : Places S X, exp (14 * (log (normP j) / (normP j)^2)) := by
      rw [← Fintype.prod_sum f]
      refine prod_le_prod (fun j _ => sum_nonneg fun e _ => ?_)
        (fun j _ => correction_row_bound (normP_lower j))
      unfold f
      exact mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (hl j)))
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (prime_decay_bound S hx hm) (by norm_num))

end QuadraticTwists.Hilbert.Hecke
