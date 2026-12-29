import HilbertSpectral

/-! §28. The two Mertens estimates are used at X and Y after excluding
the fixed places. All sums count prime ideals, including equal norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
variable {P : Type} [Fintype P] [DecidableEq P]

theorem ranges (p : P → ℝ) (r : Finset P) {X K R A : ℝ}
    (hx : 1 < X) (hk : X ≤ K) (hr : 0 < R) (he : log (log K) = R)
    (upper : ∑ j, 1/p j ≤ log (log X) + A)
    (lower : log (log (K ^ (1/R^4 : ℝ))) - A ≤ ∑ j ∈ r, 1/p j) :
    (∑ j, 1/p j) ≤ R+A ∧ (∑ j ∈ univ \ r, 1/p j) ≤ 4*log R+2*A := by
  have hk' := hx.trans_le hk
  have hu := upper.trans (add_le_add_right
    (log_le_log (log_pos hx) (log_le_log (zero_lt_one.trans hx) hk)) A)
  rw [he] at hu
  rw [log_rpow (zero_lt_one.trans hk'), log_mul (by positivity) (log_pos hk').ne',
    log_div one_ne_zero (by positivity), log_one, log_pow, he] at lower
  refine ⟨hu,?_⟩
  have h := sum_sdiff (f := fun j => 1/p j) (subset_univ r)
  norm_num only [Nat.cast_ofNat] at lower
  linarith

theorem cubic_control {Q : Type*} {q : Q → ℝ} (s : Finset Q)
    (hz : Summable (fun j => 1/(q j)^(3/2:ℝ))) (hq : ∀ j, 0 < q j) :
    ∑ j ∈ s, 1/(q j)^(3/2:ℝ) ≤ ∑' j, 1/(q j)^(3/2:ℝ) :=
  hz.sum_le_tsum s (fun j _ => by have := hq j; positivity)

omit [DecidableEq P] in
theorem short_sum {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) (r : Finset P) {Y M : ℝ}
    (hr : ∀ j ∈ r, p j ≤ Y) (hm : (∑ j, 1/p j) ≤ M) :
    ∑ j ∈ r, |1/√(p j)| ≤ √Y*M := by
  have h (j : P) : 0 < p j := by linarith [hp j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ r) (fun j _ _ =>
      div_nonneg zero_le_one (h j).le)).trans hm) (sqrt_nonneg Y))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hs := sqrt_pos.mpr (h j)
  rw [abs_of_pos (by positivity),← mul_div_assoc,mul_one,div_le_div_iff₀ hs (h j),one_mul]
  simpa [sq_sqrt (h j).le,← sq] using
    mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hr j hj)) hs.le

end QuadraticTwists.Hilbert.Hecke
