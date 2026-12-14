import QuadraticTwists.Mono
import QuadraticTwists.MixedTrace
import Mathlib.NumberTheory.ArithmeticFunction

/-! # Normalized coefficients of the two-twist diagonal in §9

The normalized character coefficients are completely multiplicative.
Their Dirichlet convolution is multiplicative and obeys a first-order
recursion at each prime, including primes of either conductor.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset

def crossCoeff (X Y : Twist) (n : ℕ) : ℝ :=
  ∑ u ∈ n.divisors, alpha X u * alpha Y (n/u)

theorem mixedMain_eq (R : Pair) (r : ℕ) :
    mixedMain R r = 4*Lproduct R * crossCoeff R.D₁ R.D₂ r := by
  rw [MixedTrace.mixed_main,crossCoeff,← Finset.sum_mul]
  unfold MixedTrace.constant
  ring

variable (X Y : Twist)

theorem crossCoeff_one : crossCoeff X Y 1 = 1 := by
  simp [crossCoeff,alpha_one]

theorem crossCoeff_coprime {m n : ℕ} (hc : m.Coprime n) :
    crossCoeff X Y (m*n) = crossCoeff X Y m * crossCoeff X Y n := by
  let A (D : Twist) : ArithmeticFunction ℝ := ⟨alpha D,by simp [alpha]⟩
  have ha (D : Twist) : (A D).IsMultiplicative :=
    ⟨alpha_one D,fun {a b} _ => SecondStart.alpha_mul D a b⟩
  have hx (r : ℕ) : crossCoeff X Y r = (A X * A Y) r := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => A X a * A Y b)]
    rfl
  rw [hx,hx,hx,((ha X).mul (ha Y)).map_mul_of_coprime hc]

theorem crossCoeff_prime {p : ℕ} (hp : p.Prime) :
    crossCoeff X Y p = alpha X p + alpha Y p := by
  rw [crossCoeff,hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
  simp [alpha_one,Nat.div_self hp.pos,add_comm]

theorem crossCoeff_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    crossCoeff X Y (p^(k+1)) =
      alpha X p * crossCoeff X Y (p^k) + alpha Y (p^(k+1)) := by
  rw [crossCoeff,crossCoeff,Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,
    sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,alpha_one,one_mul,Nat.div_one]
  refine congrArg (· + alpha Y (p^(k+1))) (sum_congr rfl ?_)
  intro i _
  rw [pow_succ' p i,pow_succ' p k,Nat.mul_div_mul_left _ _ hp.pos,
    SecondStart.alpha_mul,mul_assoc]

theorem crossCoeff_square {p : ℕ} (hp : p.Prime) :
    crossCoeff X Y (p^2) = alpha X p ^ 2 + alpha X p * alpha Y p + alpha Y p ^ 2 := by
  rw [crossCoeff_succ X Y hp 1,pow_one,crossCoeff_prime X Y hp,
    pow_two p,SecondStart.alpha_mul]
  ring

end QuadraticTwists.Arithmetic.Sieve
