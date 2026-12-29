import HilbertBoxParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §27. Keep one shift integrated. The scaled derivatives of its
kernel have an explicit recurrence, valid also for signed shifts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set MeasureTheory

def weight : ℕ → ℝ
  | 0 => 1
  | n+1 => -((3+2*(n:ℝ))/2) * weight n

def kernel (A : ℝ → ℝ) (V h : ℝ) (n : ℕ) (s t : ℝ) :=
  A t * weight n * V^n / (√(V*s-t*h))^(3+2*n)

theorem kernel_step (A : ℝ → ℝ) (V h : ℝ) (n : ℕ) {s t : ℝ} (hy : 0 < V*s-t*h) :
    HasDerivAt (fun v => kernel A V h n v t) (kernel A V h (n+1) s t) s := by
  have a := (((hasDerivAt_id' s).const_mul V).sub_const (t*h)).sqrt hy.ne'
  unfold kernel
  apply ((hasDerivAt_const s (A t * weight n * V^n)).div (a.pow (3+2*n))
    (by dsimp; positivity)).congr_deriv
  rw [weight,show 3+2*(n+1) = 3+2*n+2 by omega,show 3+2*n-1 = 2+2*n by omega,
    show 3+2*n = 2+2*n+1 by omega]
  push_cast
  rw [pow_add,pow_succ,pow_succ]
  field_simp
  ring

theorem kernel_bound (A : ℝ → ℝ) {V h s t : ℝ} (n : ℕ)
    (hv : 0 < V) (hy : V/8 ≤ V*s-t*h) {B : ℝ}
    (hb : |A t| ≤ B * (√V)^3) :
    ‖kernel A V h n s t‖ ≤ 64 * B * |weight n| * 8^n := by
  have py : 0 < V*s-t*h := by linarith
  have ha : √V ≤ 4*√(V*s-t*h) := by
    nlinarith [sqrt_nonneg V,sqrt_nonneg (V*s-t*h),sq_sqrt hv.le,sq_sqrt py.le]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) (by positivity)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) ha 3) hB
  have hd := pow_le_pow_left₀ hv.le (show V ≤ 8*(V*s-t*h) by linarith) n
  rw [norm_eq_abs,kernel,abs_div,abs_of_pos (by positivity : 0 < (√(V*s-t*h))^(3+2*n)),
    abs_mul,abs_mul,abs_of_pos (by positivity : 0 < V^n),div_le_iff₀ (by positivity),
    pow_add,pow_mul,sq_sqrt py.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hb.trans hc) (abs_nonneg (weight n)))
    hd (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow (8:ℝ)]
  ring

end QuadraticTwists.Hilbert.Phase
