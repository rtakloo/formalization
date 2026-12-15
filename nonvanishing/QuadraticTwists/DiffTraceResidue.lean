import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Monomial Mellin residues of §21.1. This is the limiting calculation
after the gamma and incomplete zeta substitutions. No sign or size
condition on u,v is needed, including reversed integration intervals. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open MeasureTheory Finset

/-- Coefficient of z^n in exp(x z). -/
def ec (x : ℝ) (n : ℕ) : ℝ := x^n / n.factorial

theorem ec_add (x y : ℝ) (n : ℕ) :
    ec (x+y) n = ∑ k ∈ range (n+1), ec x k * ec y (n-k) := by
  unfold ec
  rw [add_pow, Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← Nat.choose_mul_factorial_mul_factorial hk', Nat.cast_mul, Nat.cast_mul]
  field_simp; ring

/-- Coefficient of (s²)^n in exp(s²) times the truncation of exp(-s²).
The whole principal part for order j only uses n ≤ j/2. -/
theorem cancellation (j n : ℕ) (hn : 2*n ≤ j) :
    (∑ k ∈ range (n+1), if 2*k ≤ j then ec (-1) k * ec 1 (n-k) else 0) =
      if n = 0 then 1 else 0 := by
  have he : (∑ k ∈ range (n+1), if 2*k ≤ j then ec (-1) k * ec 1 (n-k) else 0)
      = ec (-1+1) n := by
    rw [ec_add]
    refine sum_congr rfl fun k hk => if_pos ?_
    have := mem_range.mp hk
    omega
  rw [he,neg_add_cancel]
  by_cases h : n = 0
  · simp [h, ec]
  · simp [h, ec, zero_pow h]

def beta (j b : ℕ) (L : ℝ) := ∫ x in (0:ℝ)..L, (L-x)^j * x^b

theorem beta_step (j b : ℕ) (L : ℝ) :
    ((b:ℝ)+1) * beta (j+1) b L = ((j:ℝ)+1) * beta j (b+1) L := by
  have hi : Continuous (fun x : ℝ => (L-x)^j * x^(b+1)) := by fun_prop
  have hj : Continuous (fun x : ℝ => (L-x)^(j+1) * x^b) := by fun_prop
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => (L-y)^(j+1) * y^(b+1))
        (((b:ℝ)+1)*((L-x)^(j+1)*x^b) - ((j:ℝ)+1)*((L-x)^j*x^(b+1))) x := by
    convert (((hasDerivAt_id' x).const_sub L).pow (j+1)).mul ((hasDerivAt_id' x).pow (b+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have hi' := ((continuous_const (y := ((j:ℝ)+1))).mul hi).intervalIntegrable (μ := volume) 0 L
  have hj' := ((continuous_const (y := ((b:ℝ)+1))).mul hj).intervalIntegrable (μ := volume) 0 L
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hj'.sub hi')
  rw [intervalIntegral.integral_sub hj' hi',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  apply sub_eq_zero.mp
  simpa [beta] using h

/-- Residue of j! b! exp(Lz) / z^(j+b+2), for all j and b. -/
theorem beta_residue (j b : ℕ) (L : ℝ) :
    beta j b L = (j.factorial : ℝ) * b.factorial * ec L (j+b+1) := by
  induction j generalizing b with
  | zero =>
    simp only [beta,pow_zero,one_mul,integral_pow,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,zero_pow (Nat.succ_ne_zero _),sub_zero,ec,Nat.factorial_succ]
    push_cast
    field_simp; ring
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : (b:ℝ)+1 ≠ 0)
    rw [beta_step,ih,show j.succ+b+1 = j+(b+1)+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring

/-- Explicit shifted polynomial after combining the two limiting residues. -/
def diagonal (j k : ℕ) (u v : ℝ) :=
  ∑ b ∈ range (k+1), ((k.choose b : ℝ) * (-1)^b * (1-v)^(k-b)) *
    ((j.factorial:ℝ)*b.factorial*ec (1-u) (j+b+1))

theorem diagonal_eq (j k : ℕ) (u v : ℝ) :
    diagonal j k u v = (∫ x in u..1, (x-u)^j * (x-v)^k) := by
  let f := fun x : ℝ => (x-u)^j * (x-v)^k
  have he (x : ℝ) : f (1-x) =
      ∑ b ∈ range (k+1), ((k.choose b : ℝ) * (-1)^b * (1-v)^(k-b)) *
        (((1-u)-x)^j * x^b) := by
    unfold f
    rw [show 1-x-v = (-1)*x+(1-v) by ring,add_pow,Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_pow]
    ring
  change _ = ∫ x in u..1, f x
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-u) f 1
  rw [sub_zero,sub_sub_cancel] at h
  rw [← h]
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact sum_congr rfl fun b _ => by rw [intervalIntegral.integral_const_mul,← beta_residue]; rfl

end QuadraticTwists.DiffTrace
