import HilbertMixedReal

/-! §25. Absolute convergence estimate for the real identity cell,
including the multiplicative density. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

theorem mixed_decay {k z : ℝ} (hk : 4 ≤ k) (hz : 0 < z) :
    upperDecay k z / |z| ≤ 1 / (1 + z^2) := by
  have hp : 0 < 1+z := by positivity
  calc
    _ = z^(k/2-1) / (1+z)^(k-1) := by
      rw [upperDecay,abs_of_pos hz,Real.rpow_sub hz,Real.rpow_one,div_right_comm]
    _ ≤ (1+z)^(k/2-1) / (1+z)^(k-1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hz.le (by linarith) (by linarith))
        (Real.rpow_nonneg hp.le _)
    _ = (1+z)^(-(k/2)) := by rw [← Real.rpow_sub hp]; ring_nf
    _ ≤ (1+z)^(-(2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ _ := by
      rw [Real.rpow_neg hp.le,Real.rpow_two,← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < 1 + z^2) (by nlinarith)

theorem mixed_real_fiber (n : ℕ) (hn : 3 ≤ n) (z : ℝ) :
    Integrable (fun b : ℝ => charOne b * realProjector n (mixedMatrix z none b)) ∧
    (∫ b : ℝ, ‖charOne b * realProjector n (mixedMatrix z none b)‖) / |z| ≤
      (‖upperScalar n‖ * Real.pi) * (1 / (1 + z^2)) := by
  by_cases hz : 0 < z
  · let u := fun b : ℝ => charOne b * upperProfile n z (-b)
    have hu : Continuous u := by
      have hc : Continuous charOne := by unfold charOne; fun_prop
      exact hc.mul ((upper_profile_continuous n hz).comp continuous_neg)
    have he (b : ℝ) : ‖u b‖ ≤ z^(((n+1:ℕ):ℝ)/2) / ‖((1+z:ℝ):ℂ) + b*Complex.I‖^(n+1) := by
      have he' : ‖((1+z:ℝ):ℂ) + (-b:ℝ)*Complex.I‖ = ‖((1+z:ℝ):ℂ) + b*Complex.I‖ := by
        simpa using (Complex.norm_conj (((1+z:ℝ):ℂ) + b*Complex.I))
      unfold u
      rw [norm_mul,char_norm,one_mul,upper_profile_abs n hz,he']
      simp
    obtain ⟨hi,hm⟩ := upper_real hz (k := n+1) (by omega) u hu.aestronglyMeasurable he
    have hf (b : ℝ) : charOne b * realProjector n (mixedMatrix z none b) = upperScalar n * u b := by
      rw [mixed_real_identity,if_pos hz,mul_left_comm]
    simp_rw [hf]
    refine ⟨hi.const_mul _,?_⟩
    simp_rw [norm_mul]
    rw [integral_const_mul,mul_div_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (div_le_div_of_nonneg_right hm (abs_nonneg z)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mixed_decay (by exact_mod_cast (show 4 ≤ n+1 by omega)) hz)
      Real.pi_pos.le
  simp only [mixed_real_identity,if_neg hz,mul_zero,norm_zero,integral_zero,zero_div]
  exact ⟨integrable_zero _ _ _,by positivity⟩

end QuadraticTwists.Hilbert.Hecke
