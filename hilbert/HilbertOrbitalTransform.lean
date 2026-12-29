import HilbertOrbitalSeries

/-! §25. Double transform of the real WW open cell. The single
Fourier integral at frequency one is the external analytic input.
The exponent k is n+1 and r is the positive square root of b. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex

def freq : ℂ := 2*Real.pi
def charOne (x : ℝ) := exp (freq * x * I)
def ampOne (n : ℕ) (y : ℝ) := charOne y / line y ^ (n+1)
def gammaOne (n : ℕ) (a : ℂ) := freq^(n+1)/(n.factorial:ℂ) * exp (-freq*a)

def FourierOne : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ a : ℂ, 0 < a.re →
    (∫ x : ℝ, charOne x / (a+x*I)^(n+1)) = gammaOne n a

def orbital (n : ℕ) (r : ℝ) :=
  ∫ y : ℝ, ∫ x : ℝ, charOne x * charOne y / (line x*line y+(r:ℂ)^2)^(n+1)

theorem shifted_positive (r y : ℝ) : 0 < (1+(r:ℂ)^2/line y).re := by
  rw [div_eq_mul_inv,← ofReal_pow,add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re]
  have h : (line y).re = 1 := by simp [line]
  rw [h]
  have := normSq_nonneg (line y)
  positivity

theorem first_fourier (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) (r y : ℝ) :
    (∫ x : ℝ, charOne x * charOne y / (line x*line y+(r:ℂ)^2)^(n+1)) =
    gammaOne n 1 * (ampOne n y * exp ((-freq*(r:ℂ)^2)/line y)) := by
  let a := 1+(r:ℂ)^2/line y
  have hd (x : ℝ) : line x * line y + (r:ℂ)^2 = (a+x*I)*line y := by
    unfold a
    rw [add_mul,add_mul,div_mul_cancel₀ _ (line_ne y)]
    unfold line
    ring
  have he (x : ℝ) : charOne x * charOne y / (line x*line y+(r:ℂ)^2)^(n+1) =
      charOne x / (a+x*I)^(n+1) * ampOne n y := by
    rw [hd,mul_pow,ampOne,div_mul_div_comm]
  simp_rw [he]
  rw [integral_mul_const,hf n hn a (shifted_positive r y),gammaOne,gammaOne,
    show -freq*a = -freq*1 + (-freq*(r:ℂ)^2)/line y by unfold a; ring,exp_add]
  ring

theorem second_fourier (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    (∫ y : ℝ, ampOne n y / line y^m) = gammaOne (n+m) 1 := by
  simp only [ampOne,div_div,← pow_add,show n+1+m=n+m+1 by omega,line]
  exact hf _ (by omega) _ (by simp)

theorem orbital_sum (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) (r : ℝ)
    (hi : Integrable (ampOne n)) :
    HasSum (fun m : ℕ => gammaOne n 1 *
      ((-freq*(r:ℂ)^2)^m / m.factorial * gammaOne (n+m) 1)) (orbital n r) := by
  have h := (expand_integral hi (-freq*(r:ℂ)^2)).mul_left (gammaOne n 1)
  unfold orbital
  simp_rw [first_fourier hf n hn r]
  rw [integral_const_mul]
  simpa only [second_fourier hf n hn] using h

end QuadraticTwists.Hilbert.Hecke
