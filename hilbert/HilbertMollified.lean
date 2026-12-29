import HilbertCoefficients

/-! §28. Support, coefficient mass and evaluation of the polynomial used
before Fourier inversion. The Euler majorant avoids any injectivity of p. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Squarefree QuadraticTwists.Hilbert.Primes
variable {P : Type} [Fintype P] [DecidableEq P]

def cap (p : P → ℝ) := ∏ j, (1+2/(p j-1))
def divCap (p : P → ℝ) := ∏ j, (1+2/p j)

theorem divisor_sum (p a : P → ℝ) (w : Divisor P → ℝ) :
    (∑ m : Divisor P, tau ((moll p a w).deg m) / index p m) = divCap p := by
  let f := fun j (b : Bool) => if b then 2/p j else 1
  have he : divCap p = ∏ j, ∑ b, f j b := by
    exact prod_congr rfl fun j _ => by simp [Fintype.sum_bool,f,add_comm]
  rw [he,Fintype.prod_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold tau index
  rw [← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  change (((if m j then 1 else 0 : ℕ):ℝ)+1) / (if m j then p j else 1) = f j (m j)
  cases hj : m j <;> norm_num [f]

theorem budget_bound {p a : P → ℝ} (hp : ∀ j, 1 < p j) (ha : ∀ j, a j = 1/√(p j))
    {X : ℝ} {w : Divisor P → ℝ} (hw : ∀ d, |w d| ≤ 1)
    (hs : ∀ d, X < index p d → w d = 0) :
    budget (moll p a w) ≤ cap p * √X * divCap p := by
  rw [moll_budget p a w hp ha, ← divisor_sum p a w, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have ht : 0 ≤ tau ((moll p a w).deg m) := prod_nonneg fun _ _ => by positivity
  have hi : 0 < index p m := prod_pos fun j _ => by split <;> linarith [hp j]
  have hb : |coeff p w m| ≤ cap p := coeff_bound hp hw m
  have hc := (abs_nonneg _).trans hb
  by_cases h : index p m ≤ X
  · have he : 0 < √(index p m) := sqrt_pos.mpr hi
    have heq : |coeff p w m| * tau ((moll p a w).deg m) / √(index p m) =
        |coeff p w m| * √(index p m) * (tau ((moll p a w).deg m) / index p m) := by
      field_simp
      ring_nf
      rw [sq_sqrt hi.le]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hb (sqrt_le_sqrt h)
      (sqrt_nonneg _) hc) (div_nonneg ht hi.le)
  rw [coeff_zero hp hs m (lt_of_not_ge h),abs_zero,zero_mul,zero_div]
  positivity

def amplified (p a : P → ℝ) (w : Divisor P → ℝ) (r : Finset P) (J : ℕ) :=
  power (mul (moll p a w) (power (linear r a J) J)) 2

theorem amplified_value (p a : P → ℝ) (w : Divisor P → ℝ) (r : Finset P)
    (J : ℕ) (x : P → ℝ) :
    value (amplified p a w r J) x =
    ((∑ m : Divisor P, coeff p w m * ∏ j, if m j then a j*x j else 1) *
      Typical.amp J (∑ j ∈ r, a j*x j))^2 := by
  rw [amplified,power_value,value_mul,power_value,linear_value,moll_value]
  rfl

theorem amplified_support {p : P → ℝ} (hp : ∀ j, 1 < p j) (a : P → ℝ)
    {X Y : ℝ} {w : Divisor P → ℝ} (hw : ∀ d, X < index p d → w d = 0)
    (r : Finset P) (J : ℕ) (hy : 1 ≤ Y) (hr : ∀ j ∈ r, p j ≤ Y) :
    Supported p (amplified p a w r J) (X^2 * Y^(2*J)) := by
  have h := fun j => (hp j).le
  rw [mul_comm 2 J,pow_mul,← mul_pow]
  exact power_support h (support_mul h (moll_support hp a hw)
    (power_support h (linear_support r a p J hy hr) J)) 2

theorem amplified_cost (p a : P → ℝ) (w : Divisor P → ℝ) (r : Finset P) (J : ℕ) :
    let F := amplified p a w r J
    ∑ i, |F.coef i| ≤ budget (moll p a w)^2 * (1+(2/J)*∑ j ∈ r, |a j|)^(2*J) := by
  apply (absolute_sum _).trans_eq
  rw [amplified,power_budget,budget_mul,power_budget,linear_budget,mul_pow,← pow_mul,mul_comm J 2]

end QuadraticTwists.Hilbert.Hecke
