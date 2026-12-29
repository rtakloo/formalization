import HilbertOrbitalTransform

/-! §25. Divide the WW orbital integral by the real diagonal.
The defining Bessel series uses z = argument / 2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex MeasureTheory

def besselTerm (n : ℕ) (z : ℂ) (m : ℕ) :=
  (-1:ℂ)^m * z^(2*m+n) / ((m.factorial:ℂ)*(n+m).factorial)

def realDiagonal (n : ℕ) := gammaOne n 1 * exp (-freq)

theorem gammaOne_ne (n : ℕ) : gammaOne n 1 ≠ 0 := by
  have hp : freq ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hp)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (exp_ne_zero _)

theorem amp_integrable (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) : Integrable (ampOne n) := by
  by_contra h
  apply gammaOne_ne n
  rw [← hf n hn 1 (by simp)]
  exact integral_undef h

theorem bessel_coefficient (n m : ℕ) (r : ℝ) :
    ((r:ℂ)^(n+1)/realDiagonal n) * (gammaOne n 1 *
      ((-freq*(r:ℂ)^2)^m / m.factorial * gammaOne (n+m) 1)) =
    freq*r*besselTerm n (freq*r) m := by
  rw [realDiagonal,show gammaOne (n+m) 1 =
      freq^(n+m+1) / ((n+m).factorial:ℂ) * exp (-freq) by simp [gammaOne]]
  rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (gammaOne_ne n) (exp_ne_zero _))]
  unfold besselTerm
  rw [show -freq = (-1:ℂ)*freq by ring, mul_pow, mul_pow, ← pow_mul,
    show n+m+1 = n+1+m by omega, pow_add freq (n+1),pow_succ freq,
    mul_pow,pow_add (freq) (2*m),pow_add (r:ℂ) (2*m),pow_succ (r:ℂ)]
  ring

theorem orbital_bessel (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    ((r:ℂ)^(n+1)/realDiagonal n) * orbital n r =
      freq*r * ∑' m, besselTerm n (freq*r) m := by
  have h := (orbital_sum hf n hn r (amp_integrable hf n hn)).mul_left
    ((r:ℂ)^(n+1)/realDiagonal n)
  simp only [bessel_coefficient] at h
  rw [← h.tsum_eq,tsum_mul_left]

end QuadraticTwists.Hilbert.Hecke
