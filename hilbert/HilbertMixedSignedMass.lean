import HilbertMixedSignedFiber
import HilbertMixedRegularJoint

/-! §25. Take absolute values only after additive integration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory

def mixedGammaRadial (l : ℕ) (t z : ℝ) :=
  if 0 < z then mixedRatio z t ^ l * Real.exp (-(2*π)*mixedRatio z t) / z else 0

theorem mixed_signed_mass (n : ℕ) (hn : 3 ≤ n) (hf : MixedFourierLaw n)
    (he : Even (n+1)) (t : ℝ) :
    ‖mixedArch n (some t)‖ ≤ projMass n * Real.exp (-2*π) *
      ∫ z, mixedGammaRadial ((n+1)/2) t z := by
  have hm : 0 < projMass n := by
    have : 0 < n := by omega
    unfold projMass
    positivity
  unfold mixedArch
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : 0 < z
  · obtain ⟨c,hc,h⟩ := mixed_signed_fiber n hf he z t hz
    have hu := mixed_ratio_pos hz t
    rw [h,norm_div,norm_mul,hc,one_mul,mixedRealValue,if_pos hu,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),Complex.norm_real,Real.norm_eq_abs,abs_abs,
      abs_of_pos hz,mixedGammaRadial,if_pos hz,mul_div_assoc]
  simp [mixed_real_nonpos n z t _ (not_lt.mp hz),mixedGammaRadial,hz]

end QuadraticTwists.Hilbert.Hecke
