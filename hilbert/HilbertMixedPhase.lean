import HilbertMixedCleared
import HilbertMixedDenomReal

/-! §25. Separate the phase independent of the additive variable
from the translated upper profile in the regular real cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex

theorem mixed_phase (n : ℕ) (z t : ℝ) (hz : 0 < z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ b : ℝ,
      realProjector n (mixedMatrix z (some t) b) =
        upperScalar n * c * upperProfile n (mixedRatio z t) (-(b+mixedOffset z t)) := by
  let u := mixedRatio z t
  have hu : 0 < u := mixed_ratio_pos hz t
  have hsq : ‖(z:ℂ)-t*I‖^2 = z^2+t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  have hn : ‖(z:ℂ)-t*I‖ * Real.sqrt u = Real.sqrt z := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,hsq,Real.sq_sqrt hu.le,Real.sq_sqrt hz.le]
    exact mul_div_cancel₀ z (by positivity : z^2+t^2 ≠ 0)
  refine ⟨(I * (Real.sqrt z:ℂ) / (((z:ℂ)-t*I) * Real.sqrt u))^(n+1),?_,?_⟩
  · rw [norm_pow,norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_real,norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hn,div_self (Real.sqrt_pos.mpr hz).ne',one_pow]
  intro b
  have hp := pow_ne_zero (n+1) (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne')
  rw [mixed_cleared n z t b hz,mixed_real_factor z t b hz,upperProfile,
    ofReal_neg,neg_mul,sub_neg_eq_add,div_pow,mul_pow I,mul_pow ((z:ℂ)-t*I),
    mul_pow ((z:ℂ)-t*I),mul_assoc (upperScalar n) (_ / _) (_ / _),div_mul_div_comm]
  rw [mul_right_comm (((z:ℂ)-t*I)^(n+1)) ((Real.sqrt u:ℂ)^(n+1)),
    mul_div_mul_right _ _ hp,← mul_div_assoc,← mul_assoc]

end QuadraticTwists.Hilbert.Hecke
