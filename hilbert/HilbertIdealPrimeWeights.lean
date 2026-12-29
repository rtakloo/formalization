import HilbertIdealMangoldtSum

/-! §28 lines 6475–6483 and 6595–6622. Sum the two error weights in
the ideal Mangoldt expansion using the linear prime ideal estimate.
Dyadic subdivision uses (Y/2,Y] and never identifies equal norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter
open scoped Classical
set_option maxHeartbeats 850000
variable {F : Type} [Field F] [NumberField F] {A X δ : ℝ}

theorem prime_weight_dyadic
    (cheb : ∀ Y : ℝ, 2 ≤ Y → (∑ q : Places (F:=F) ∅ Y, log (normP q)) ≤ A*Y)
    (hx : 1 ≤ X) (w G H : ℝ → ℝ)
    (base : ∀ Y, 1 ≤ Y → Y < 2 → 0 ≤ H Y)
    (step : ∀ Y, 2 ≤ Y → Y ≤ X →
      0 ≤ G Y ∧ (∀ p, Y/2 < p → p ≤ Y → w p ≤ G Y) ∧ H (Y/2) + A*Y*G Y ≤ H Y) :
    ∑ q : Places (F:=F) ∅ X, log (normP q) * w (normP q) ≤ H X := by
  let f := fun q : Places (F:=F) ∅ X => log (normP q)
  let g := fun q : Places (F:=F) ∅ X => f q * w (normP q)
  let t := fun Y => univ.filter (fun q : Places (F:=F) ∅ X => normP q ≤ Y)
  have pref (Y : ℝ) (hy : 2 ≤ Y) (hu : Y ≤ X) : ∑ q ∈ t Y, f q ≤ A*Y := by
    refine le_trans (le_of_eq (Eq.symm ?_)) (cheb Y hy)
    refine sum_bij (fun q _ => (⟨q.val,q.property.1,q.property.2.1,q.property.2.2.1,
      q.property.2.2.2.trans hu⟩ : Places (F:=F) ∅ X)) ?_ ?_ ?_ ?_
    · intro q _
      exact mem_filter.mpr ⟨mem_univ _,q.property.2.2.2⟩
    · intro i _ j _ he
      exact Subtype.ext (congrArg (fun q : Places (F:=F) ∅ X => q.val) he)
    · intro q hq
      exact ⟨⟨q.val,q.property.1,q.property.2.1,q.property.2.2.1,(mem_filter.mp hq).2⟩,
        mem_univ _,rfl⟩
    · intro q _
      rfl
  have aux (n : ℕ) (Y : ℝ) (hy : 1 ≤ Y) (hu : Y ≤ X) (hn : Y < 2^n) :
      ∑ q ∈ t Y, g q ≤ H Y := by
    induction n generalizing Y with
    | zero => simp at hn; linarith
    | succ n ih =>
      by_cases h : Y < 2
      · have he : t Y = ∅ := eq_empty_iff_forall_not_mem.mpr fun q hq =>
          not_le_of_gt h ((normP_lower q).trans (mem_filter.mp hq).2)
        rw [he,sum_empty]
        exact base Y hy h
      obtain ⟨hp,hg,hs⟩ := step Y (le_of_not_gt h) hu
      rw [pow_succ] at hn
      have hi := ih (Y/2) (by linarith) (by linarith) (by linarith)
      have sub : t (Y/2) ⊆ t Y := by
        intro q hq
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2.trans (by linarith)⟩
      rw [← sum_sdiff sub,add_comm]
      refine (add_le_add hi ?_).trans hs
      calc
        _ ≤ ∑ q ∈ t Y \ t (Y/2), f q * G Y := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
          exact mul_le_mul_of_nonneg_left
            (hg _ (lt_of_not_ge fun e => h2 (mem_filter.mpr ⟨mem_univ _,e⟩)) (mem_filter.mp h1).2)
            (log_nonneg (one_le_two.trans (normP_lower q)))
        _ ≤ A * Y * G Y := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun q _ _ => log_nonneg (one_le_two.trans (normP_lower q)))).trans
            (pref Y (le_of_not_gt h) hu)) hp
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_gt_atTop X)).exists
  have he : t X = univ := filter_true_of_mem fun q _ => q.property.2.2.2
  rw [← he]
  exact aux n X hx le_rfl hn

def primeWeightCost (A δ : ℝ) := 2*A / (1 - (2:ℝ)^(1-δ)/2)

theorem prime_weight_fraction (ha : 0 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1)
    (cheb : ∀ Y : ℝ, 2 ≤ Y → (∑ q : Places (F:=F) ∅ Y, log (normP q)) ≤ A*Y)
    (hx : 1 ≤ X) :
    ∑ q : Places (F:=F) ∅ X, log (normP q) * (X/normP q)^(1-δ) ≤ primeWeightCost A δ * X := by
  have hX := zero_lt_one.trans_le hx
  let e := 1-δ
  have he : 0 ≤ e := sub_nonneg.mpr hd'
  have h2 : (2:ℝ)^e < 2 := by
    simpa using rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) (show e < 1 by unfold e; linarith)
  let C := primeWeightCost A δ
  have hden : 0 < 1 - (2:ℝ)^e/2 := by linarith
  have hc : 0 ≤ C := div_nonneg (by positivity) hden.le
  have eq : C * (1 - (2:ℝ)^e/2) = 2*A := div_mul_cancel₀ _ hden.ne'
  let H := fun Y : ℝ => C*Y*(X/Y)^e
  have hH : H X = C*X := by simp [H,div_self hX.ne']
  change _ ≤ C*X
  rw [← hH]
  refine prime_weight_dyadic cheb hx (fun p => (X/p)^e) (fun Y => 2*(X/Y)^e) H ?_ ?_
  · intro Y hY _
    have : 0 < Y := by linarith
    unfold H
    positivity
  intro Y hY _
  have hy : 0 < Y := by linarith
  have hq : (X/(Y/2))^e = (2:ℝ)^e*(X/Y)^e := by
    rw [show X/(Y/2) = 2*(X/Y) by ring,mul_rpow (by norm_num) (by positivity)]
  refine ⟨by positivity,?_,?_⟩
  · intro p hp _
    exact (rpow_le_rpow (div_nonneg hX.le (by linarith))
      (div_le_div_of_nonneg_left hX.le (by positivity : 0 < Y/2) hp.le) he).trans
      (hq.trans_le (mul_le_mul_of_nonneg_right h2.le (by positivity)))
  unfold H
  rw [hq]
  apply le_of_eq
  linear_combination -Y*(X/Y)^e*eq

theorem prime_weight_square (ha : 0 ≤ A)
    (cheb : ∀ Y : ℝ, 2 ≤ Y → (∑ q : Places (F:=F) ∅ Y, log (normP q)) ≤ A*Y)
    (hx : 1 ≤ X) :
    ∑ q : Places (F:=F) ∅ X, log (normP q) / (normP q)^2 ≤ 4*A := by
  let H := fun Y : ℝ => 4*A-4*A/Y
  simp only [div_eq_mul_inv]
  refine le_trans (prime_weight_dyadic cheb hx (fun p => (p^2)⁻¹) (fun Y => 4/Y^2) H ?_ ?_)
    (sub_le_self _ (div_nonneg (by positivity) (zero_le_one.trans hx)))
  · intro Y hY _
    exact sub_nonneg.mpr (div_le_self (by positivity) hY)
  intro Y hY _
  have hy : 0 < Y := by linarith
  refine ⟨by positivity,?_,?_⟩
  · intro p hp _
    change (p^2)⁻¹ ≤ 4/Y^2
    rw [← one_div,show 4/Y^2 = 1/(Y/2)^2 by ring]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hp.le 2)
  unfold H
  apply le_of_eq
  field_simp
  ring

def mangoldtLinearCost (κ C A δ : ℝ) :=
  C * primeWeightCost A δ + 8*(|κ|+C)*A

theorem mangoldt_linear_error {κ C : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ C*Y^(1-δ))
    (cheb : ∀ Y : ℝ, 2 ≤ Y → (∑ q : Places (F:=F) ∅ Y, log (normP q)) ≤ A*Y)
    (hx : 1 ≤ X) :
    |(∑ a ∈ awayIdeals (F:=F) ∅ X, log (Ideal.absNorm a:ℝ)) - κ*X*idealPrimePrefix (F:=F) ∅ X| ≤
      mangoldtLinearCost κ C A δ * X := by
  have hX := zero_lt_one.trans_le hx
  refine (mangoldt_prefix_error hc hd.le hx count).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (prime_weight_fraction ha hd hd' cheb hx) hc)
    (mul_le_mul_of_nonneg_left (prime_weight_square ha cheb hx) (by positivity))).trans_eq ?_)
  unfold mangoldtLinearCost
  ring

theorem prime_prefix_of_log_sum {κ C B : ℝ} (hk : 0 < κ) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ C*Y^(1-δ))
    (cheb : ∀ Y : ℝ, 2 ≤ Y → (∑ q : Places (F:=F) ∅ Y, log (normP q)) ≤ A*Y)
    (hx : 1 ≤ X)
    (logs : |(∑ a ∈ awayIdeals (F:=F) ∅ X, log (Ideal.absNorm a:ℝ)) - κ*X*log X| ≤ B*X) :
    |idealPrimePrefix (F:=F) ∅ X - log X| ≤ (mangoldtLinearCost κ C A δ + B)/κ := by
  have hX := zero_lt_one.trans_le hx
  have he := mangoldt_linear_error hc ha hd hd' count cheb hx
  rw [abs_sub_comm] at he
  rw [le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ hX
  rw [mul_assoc,mul_comm _ (κ*X),← abs_of_pos (mul_pos hk hX),← abs_mul,mul_sub,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add he logs)

end QuadraticTwists.Hilbert.Hecke
