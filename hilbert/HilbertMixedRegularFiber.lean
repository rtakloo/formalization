import HilbertMixedRealProduct
import HilbertMixedRatioIntegral

/-! §25. Real regular integrand and exact fiber mass, including
the multiplicative density and the zero extension for z ≤ 0. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex

theorem mixed_regular_meas (n : ℕ) (t : ℝ) : Measurable (mixedRealJoint n (some t)) := by
  have he (z b : ℝ) : realProjector n (mixedMatrix z (some t) b) =
      if 0 < z then upperScalar n * I^(n+1) * (Real.sqrt z:ℂ)^(n+1) /
        ((b:ℂ)*t+1+z+I*(-(t:ℂ)+b*z))^(n+1) else 0 := by
    split
    · exact mixed_cleared n z t b ‹_›
    exact mixed_real_nonpos n z t b (not_lt.mp ‹_›)
  unfold mixedRealJoint
  apply Measurable.div
  · apply Measurable.mul
    · unfold charOne; fun_prop
    simp_rw [he]
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    · fun_prop
    exact measurable_const
  fun_prop

def mixedRealCost (n : ℕ) := ‖upperScalar n‖ * (∫ x : ℝ, mixedShape n x)

theorem mixed_regular_fiber (n : ℕ) (hn : 3 ≤ n) (t z : ℝ) :
    Integrable (fun b => mixedRealJoint n (some t) (z,b)) ∧
    (∫ b, ‖mixedRealJoint n (some t) (z,b)‖) =
      mixedRealCost n * mixedRadial (↑(n+1:ℕ)) t z := by
  by_cases hz : 0 < z
  · obtain ⟨hi,he⟩ := mixed_regular_real_mass n hn z t hz
    refine ⟨hi.div_const (↑|z| : ℂ),?_⟩
    simp only [mixedRealJoint,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_abs,
      integral_div,he,abs_of_pos hz,mixedRealCost,mixedRadial,if_pos hz]
    rw [mul_div_assoc]
  simp only [mixedRealJoint,mixed_real_nonpos n z t _ (not_lt.mp hz),mul_zero,zero_div,
    norm_zero,integral_zero,mixedRadial,if_neg hz]
  exact ⟨integrable_zero _ _ _,trivial⟩

end QuadraticTwists.Hilbert.Hecke
