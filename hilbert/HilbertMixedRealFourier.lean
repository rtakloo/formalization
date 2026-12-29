import HilbertMixedReal

/-! §25, the positive Fourier integral before multiplicative integration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex MeasureTheory

/-- The real positive scale specialization of the scalar transform. -/
def MixedFourierLaw (n : ℕ) : Prop :=
  ∀ a : ℝ, 1 < a → (∫ b : ℝ, charOne b / ((a:ℂ)+b*I)^(n+1)) = gammaOne n a

theorem mixed_fourier_law (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) : MixedFourierLaw n :=
  fun a ha => hf n hn a (by rw [ofReal_re]; linarith)

def mixedRealValue (n : ℕ) (z : ℝ) : ℂ :=
  if 0 < z then
    (↑(projMass n * Real.exp (-2*Real.pi) *
      (z^((n+1)/2) * Real.exp (-(2*Real.pi)*z))) : ℂ)
  else 0

theorem mixed_real_sign (n : ℕ) (even : Even (n+1)) :
    (-1:ℂ)^((n+1)/2) = I^(n+1) := by
  rw [← I_sq,← pow_mul,Nat.mul_div_cancel' even.two_dvd]

theorem mixed_real_fourier (n : ℕ) (hf : MixedFourierLaw n)
    (even : Even (n+1)) (z : ℝ) :
    (∫ b : ℝ, charOne b * realProjector n (mixedMatrix z none b)) = mixedRealValue n z := by
  by_cases hz : 0 < z
  · have he (b : ℝ) :
        charOne b * realProjector n (mixedMatrix z none b) =
        (upperScalar n * (Real.sqrt z : ℂ)^(n+1)) *
        (charOne b / (((1+z:ℝ):ℂ)+b*I)^(n+1)) := by
      rw [mixed_real_identity,if_pos hz,upperProfile,ofReal_neg,neg_mul,sub_neg_eq_add]
      ring
    simp_rw [he]
    have h : (Real.sqrt z)^(n+1) = z^((n+1)/2) := by
      have e : 2 * ((n+1)/2) = n+1 := Nat.mul_div_cancel' even.two_dvd
      calc
        _ = (Real.sqrt z)^(2*((n+1)/2)) := by rw [e]
        _ = _ := by rw [pow_mul,Real.sq_sqrt hz.le]
    rw [integral_const_mul,hf (1+z) (by linarith),gammaOne,
      ← ofReal_pow,h,mixedRealValue,if_pos hz,projMass,upperScalar,freq]
    push_cast
    rw [show -(2*(Real.pi:ℂ))*(1+z) = -2*Real.pi + -(2*Real.pi)*z by ring,
      exp_add,show 4*(Real.pi:ℂ) = 2*(2*Real.pi) by ring,mul_pow (2:ℂ) (2*Real.pi:ℂ) (n+1)]
    ring
  simp [mixed_real_identity,hz,mixedRealValue]

theorem mixed_real_fourier_weyl (n : ℕ) (hf : MixedFourierLaw n)
    (even : Even (n+1)) (z : ℝ) :
    (∫ b : ℝ, charOne b * realProjector n (mixedMatrix z (some 0) b)) =
      I^(n+1) * mixedRealValue n z⁻¹ := by
  simp_rw [mixed_real_weyl n even,mixed_real_sign n even,
    mul_left_comm (charOne _) (I^(n+1)) _]
  rw [integral_const_mul,mixed_real_fourier n hf even]

end QuadraticTwists.Hilbert.Hecke
