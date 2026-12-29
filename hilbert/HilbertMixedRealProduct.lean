import HilbertMixedDecay
import HilbertMixedGamma

/-! §25. Absolute convergence on the real product with dz db / |z|. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex

def mixedRealJoint (n : ℕ) (δ : Option ℝ) (p : ℝ × ℝ) : ℂ :=
  charOne p.2 * realProjector n (mixedMatrix p.1 δ p.2) / (↑|p.1| : ℂ)

theorem mixed_joint_meas (n : ℕ) (he : Even (n+1)) (δ : Option ℝ)
    (hd : δ = none ∨ δ = some 0) : Measurable (mixedRealJoint n δ) := by
  unfold mixedRealJoint
  apply Measurable.div
  · apply Measurable.mul
    · unfold charOne; fun_prop
    rcases hd with rfl|rfl
    · simp_rw [mixed_real_identity]
      apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      · unfold upperProfile; fun_prop
      exact measurable_const
    simp_rw [mixed_real_weyl n he,mixed_real_identity]
    apply Measurable.mul measurable_const
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst.inv)
    · unfold upperProfile; fun_prop
    exact measurable_const
  fun_prop

set_option maxHeartbeats 850000 in
theorem mixed_joint_integrable (n : ℕ) (hn : 3 ≤ n) (he : Even (n+1))
    (δ : Option ℝ) (hd : δ = none ∨ δ = some 0) :
    Integrable (mixedRealJoint n δ) (volume.prod volume) := by
  let f := fun z : ℝ => ∫ b : ℝ, ‖charOne b * realProjector n (mixedMatrix z none b)‖
  have hi : Integrable (fun z => f z / |z|) := by
    have hm := (mixed_joint_meas n he none (Or.inl rfl)).aestronglyMeasurable
      (μ := (volume : Measure ℝ).prod volume)
    have hg := hm.norm.integral_prod_right'
    simp only [mixedRealJoint,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_abs,integral_div] at hg
    refine (integrable_inv_one_add_sq.const_mul (‖upperScalar n‖ * Real.pi)).mono' hg ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (abs_nonneg _))]
    simpa only [one_div] using (mixed_real_fiber n hn z).2
  apply (integrable_prod_iff (mixed_joint_meas n he δ hd).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    rcases hd with rfl|rfl
    · exact (mixed_real_fiber n hn z).1.div_const (↑|z| : ℂ)
    simp only [mixedRealJoint,mixed_real_weyl n he,mul_left_comm (charOne _) ((-1:ℂ)^_) _]
    exact ((mixed_real_fiber n hn z⁻¹).1.const_mul ((-1:ℂ)^((n+1)/2))).div_const (↑|z| : ℂ)
  simp only [mixedRealJoint,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_abs,integral_div]
  rcases hd with rfl|rfl
  · exact hi
  simp only [mixed_real_weyl n he,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  simpa only [f,norm_mul] using (mixed_reciprocal_integrable f).mpr hi

theorem mixed_joint_integral (n : ℕ) (hn : 3 ≤ n) (he : Even (n+1))
    (δ : Option ℝ) (hd : δ = none ∨ δ = some 0) :
    (∫ p, mixedRealJoint n δ p ∂volume.prod volume) = mixedArch n δ := by
  rw [integral_prod _ (mixed_joint_integrable n hn he δ hd)]
  simp only [mixedRealJoint,integral_div,mixedArch]

end QuadraticTwists.Hilbert.Hecke
