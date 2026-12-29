import HilbertAmplifier

/-! §28. Support and uniform estimates for the squarefree coefficients.
The transform includes the endpoint, and no restriction on coincident
prime norms is imposed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Squarefree
variable {P : Type} [Fintype P] [DecidableEq P]

theorem row_bound {p : ℝ} (hp : 1 < p) (b : Bool) :
    (∑ c : Bool, |Squarefree.inv p b c|) ≤ 1 + 2/(p-1) := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  rw [Fintype.sum_bool]
  cases b
  · simp only [Squarefree.inv,abs_one,abs_of_pos (by positivity : 0 < 2/(p-1))]
    linarith
  · simp only [Squarefree.inv,neg_div,abs_neg,abs_of_pos (by positivity : 0 < p/(p-1)),
      abs_zero,add_zero]
    field_simp
    exact div_le_div_of_nonneg_right (by linarith) h.le

theorem coeff_bound {p : P → ℝ} (hp : ∀ j, 1 < p j)
    {w : Divisor P → ℝ} (hw : ∀ d, |w d| ≤ 1) (m : Divisor P) :
    |coeff p w m| ≤ ∏ j, (1 + 2/(p j-1)) := by
  unfold coeff applyTo tensor
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d : Divisor P, ∏ j, |Squarefree.inv (p j) (m j) (d j)| := by
      apply sum_le_sum
      intro d _
      rw [abs_mul,← Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw d)
    _ ≤ _ := by
      rw [← Fintype.prod_sum (fun j (c : Bool) => |Squarefree.inv (p j) (m j) c|)]
      exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (fun j _ => row_bound (hp j) _)

theorem coeff_zero {p : P → ℝ} (hp : ∀ j, 1 < p j) {X : ℝ}
    {w : Divisor P → ℝ} (hw : ∀ d, X < index p d → w d = 0)
    (m : Divisor P) (hm : X < index p m) : coeff p w m = 0 := by
  unfold coeff applyTo tensor
  refine sum_eq_zero fun d _ => ?_
  by_cases h : ∀ j, m j = true → d j = true
  · have he : index p m ≤ index p d := by
      unfold index
      apply prod_le_prod
      · intro j _
        split <;> linarith [hp j]
      intro j _
      by_cases hj : m j = true
      · simp [hj,h j hj]
      simp only [if_neg hj]
      split <;> linarith [hp j]
    rw [hw d (hm.trans_le he),mul_zero]
  push_neg at h
  obtain ⟨j,hj,hd⟩ := h
  rw [prod_eq_zero (mem_univ j) (by simp [hj,hd,Squarefree.inv]),zero_mul]

def moll (p a : P → ℝ) (w : Divisor P → ℝ) : Form P where
  Idx := Divisor P
  coef m := coeff p w m * ∏ j, if m j then a j else 1
  deg m j := if m j then 1 else 0

theorem moll_support {p : P → ℝ} (hp : ∀ j, 1 < p j) (a : P → ℝ) {X : ℝ}
    {w : Divisor P → ℝ} (hw : ∀ d, X < index p d → w d = 0) :
    Supported p (moll p a w) X := by
  intro m hm
  have he : size p ((moll p a w).deg m) = index p m := by
    refine prod_congr rfl fun j _ => ?_
    change p j ^ (if m j then 1 else 0 : ℕ) = _
    split <;> simp_all only [pow_one,pow_zero,ite_true,ite_false]
  rw [he]
  exact le_of_not_gt fun h => hm (mul_eq_zero_of_left (coeff_zero hp hw m h) _)

theorem moll_value (p a : P → ℝ) (w : Divisor P → ℝ) (x : P → ℝ) :
    value (moll p a w) x =
      ∑ m : Divisor P, coeff p w m * ∏ j, if m j then a j*x j else 1 := by
  unfold value moll Primes.basis
  refine sum_congr rfl fun m _ => ?_
  dsimp only
  rw [mul_assoc,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  cases hm : m j <;> simp [Typical.U]

theorem moll_budget (p a : P → ℝ) (w : Divisor P → ℝ)
    (hp : ∀ j, 1 < p j) (ha : ∀ j, a j = 1/√(p j)) :
    budget (moll p a w) =
      ∑ m : Divisor P, |coeff p w m| * tau ((moll p a w).deg m) / √(index p m) := by
  refine sum_congr rfl fun m _ => ?_
  have he : (∏ j, if m j then a j else 1) = 1/√(index p m) := by
    unfold index
    have h : (∏ j, √(if m j then p j else 1)) = √(∏ j, if m j then p j else 1) := by
      rw [← Real.sqrt_sq (show 0 ≤ ∏ j, √(if m j then p j else 1) from prod_nonneg fun _ _ => sqrt_nonneg _), ← prod_pow]
      congr 1
      exact prod_congr rfl fun j _ => sq_sqrt (by split <;> linarith [hp j])
    rw [one_div,← h,← prod_inv_distrib]
    exact prod_congr rfl fun j _ => by cases hm : m j <;> simp [ha,one_div]
  change |coeff p w m * (∏ j, if m j then a j else 1)| * _ = _
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/√(index p m))]
  ring

end QuadraticTwists.Hilbert.Hecke
