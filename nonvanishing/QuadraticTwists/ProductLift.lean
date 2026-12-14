import QuadraticTwists.ProductPointwise
import QuadraticTwists.ActiveLocal

/-! # Lifting a retained frequency pair to the common-period saddle -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real DoublePoisson Poisson ProductPeriod TraceError SaddleSum SaddleGeometry Sieve
open MixedTrace (firstPeriod secondPeriod Q Q_pos)
variable (P : Pair) {v u : ℕ} {t : Triple}

def mult := (firstPeriod P).copies * (secondPeriod P).copies
def lift (t : Triple) : Triple := (t.1,stretch (firstPeriod P) (secondPeriod P) t.2)

theorem mult_pos : 0 < mult P := Nat.mul_pos (firstPeriod P).pos (secondPeriod P).pos

theorem mult_sq : Q P ^ 2 = mult P * (P.D₁.q * P.D₂.q) := by
  have hi : Q P = (firstPeriod P).copies * P.D₁.q := (firstPeriod P).exact_period
  have he : Q P = (secondPeriod P).copies * P.D₂.q := (secondPeriod P).exact_period
  rw [mult,sq,← mul_mul_mul_comm (firstPeriod P).copies P.D₁.q (secondPeriod P).copies P.D₂.q,← hi,← he]

theorem lift_x : x (lift P t) = mult P * x t := by
  simp only [lift,x,stretch,Int.natAbs_mul,Int.natAbs_natCast,mult]
  ring

theorem lift_y : y (Q P^2*v) (lift P t) = mult P * y (P.D₁.q*P.D₂.q*v) t := by
  rw [y,lift_x,mult_sq,mul_assoc (mult P),← Nat.mul_sub,y]

theorem lift_candidate (ht : Candidate (P.D₁.q*P.D₂.q*v) t) :
    Candidate (Q P^2*v) (lift P t) := by
  refine ⟨ht.1,?_,?_,?_⟩
  · simp only [lift,stretch]
    rw [mul_mul_mul_comm]
    exact mul_pos (by exact_mod_cast mult_pos P) ht.2.1
  · rw [lift_x,mult_sq,mul_assoc (mult P)]
    exact Nat.mul_lt_mul_of_pos_left ht.2.2.1 (mult_pos P)
  · rw [lift_y]
    exact dvd_mul_of_dvd_right ht.2.2.2 _

theorem lift_piece (ht : 0 < t.1) (b : Grid) :
    piece P u v t b =
      CandidateSum.piece (left P) (Joint.second P) (Q P) u v (lift P t) b := by
  letI : NeZero t.1 := ⟨ht.ne'⟩
  exact (transform_stretch (firstPeriod P) (secondPeriod P) t.1 _ _).symm

theorem lift_factor :
    SaddleSum.factor (Q P^2*v) (lift P t) =
      √(mult P:ℝ) * SaddleSum.factor (P.D₁.q*P.D₂.q*v) t := by
  rw [SaddleSum.factor,lift_x,lift_y,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,← sq,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    SaddleSum.factor,Real.sqrt_eq_rpow]
  norm_num

theorem lift_ratio :
    ((lift P t).1:ℝ)*Q P / SaddleSum.factor (Q P^2*v) (lift P t) =
      (t.1:ℝ)*√((P.D₁.q:ℝ)*P.D₂.q) / SaddleSum.factor (P.D₁.q*P.D₂.q*v) t := by
  have hq : (Q P:ℝ) = √(mult P:ℝ)*√((P.D₁.q:ℝ)*P.D₂.q) := by
    rw [← Real.sqrt_mul (by positivity),← Nat.cast_mul,← Nat.cast_mul,← mult_sq,
      Nat.cast_pow,Real.sqrt_sq (by positivity)]
  have hp : 0 < (mult P:ℝ) := by exact_mod_cast mult_pos P
  rw [lift_factor,hq,← mul_assoc,mul_right_comm,mul_comm (√(mult P:ℝ)),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr hp).ne']
  rfl

end QuadraticTwists.Arithmetic.ProductTail
