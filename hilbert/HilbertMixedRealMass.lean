import HilbertMixedDecay
import HilbertMixedPhase

/-! §25. The exact regular absolute unipotent integral, before dz/z. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

def mixedShape (n : ℕ) (x : ℝ) : ℝ := 1 / ‖1+(x:ℂ)*Complex.I‖^(n+1)

theorem mixed_profile_mass (n : ℕ) (u : ℝ) (hu : 0 < u) :
    (∫ b : ℝ, ‖upperProfile n u (-b)‖) =
      (∫ x : ℝ, mixedShape n x) * upperDecay (↑(n+1:ℕ)) u := by
  let s := 1+u
  have hs : 0 < s := by unfold s; positivity
  have he (b : ℝ) : ‖upperProfile n u (-b)‖ =
      (u^(((n:ℝ)+1)/2) / s^(n+1)) * mixedShape n (s⁻¹*b) := by
    have h : ‖((1+u:ℝ):ℂ) + (-b:ℝ)*Complex.I‖ =
        ‖((1+u:ℝ):ℂ) + b*Complex.I‖ := by
      simpa using (Complex.norm_conj (((1+u:ℝ):ℂ) + b*Complex.I))
    rw [upper_profile_abs n hu,h,mixedShape,
      show ((1+u:ℝ):ℂ) + b*Complex.I =
        (s:ℂ)*(1+((s⁻¹*b:ℝ):ℂ)*Complex.I) by
          rw [Complex.ofReal_mul,Complex.ofReal_inv,mul_add,mul_one,← mul_assoc,← mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),one_mul],
      norm_mul,Complex.norm_real,norm_of_nonneg hs.le,mul_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (mixedShape n) s⁻¹,
    inv_inv,abs_of_pos hs,smul_eq_mul,upperDecay]
  push_cast
  rw [add_sub_cancel_right,Real.rpow_natCast,pow_succ]
  change _ = _ * (_ / s^n)
  field_simp
  ring

theorem mixed_regular_real_mass (n : ℕ) (hn : 3 ≤ n) (z t : ℝ) (hz : 0 < z) :
    Integrable (fun b : ℝ => charOne b * realProjector n (mixedMatrix z (some t) b)) ∧
    (∫ b : ℝ, ‖charOne b * realProjector n (mixedMatrix z (some t) b)‖) =
      (‖upperScalar n‖ * (∫ x : ℝ, mixedShape n x)) *
        upperDecay (↑(n+1:ℕ)) (mixedRatio z t) := by
  obtain ⟨c,hc,h⟩ := mixed_phase n z t hz
  let u := mixedRatio z t
  let f := fun b : ℝ => upperProfile n u (-b)
  have hu : 0 < u := mixed_ratio_pos hz t
  have hf : Continuous f := (upper_profile_continuous n hu).comp continuous_neg
  have he (b : ℝ) : ‖f b‖ ≤ u^(((n+1:ℕ):ℝ)/2) / ‖((1+u:ℝ):ℂ) + b*Complex.I‖^(n+1) := by
    have hh : ‖((1+u:ℝ):ℂ) + (-b:ℝ)*Complex.I‖ = ‖((1+u:ℝ):ℂ) + b*Complex.I‖ := by
      simpa using (Complex.norm_conj (((1+u:ℝ):ℂ) + b*Complex.I))
    unfold f
    rw [upper_profile_abs n hu,hh]
    simp
  have hi := (upper_real hu (k := n+1) (by omega) f hf.aestronglyMeasurable he).1
  have ha (b : ℝ) : ‖charOne b * realProjector n (mixedMatrix z (some t) b)‖ =
      ‖upperScalar n‖ * ‖f (b+mixedOffset z t)‖ := by
    rw [h,norm_mul,char_norm,one_mul,norm_mul,norm_mul,hc,mul_one]
  constructor
  · apply ((hi.comp_add_right (mixedOffset z t)).norm.const_mul ‖upperScalar n‖).mono'
    · have ht : Continuous charOne := by unfold charOne; fun_prop
      simp_rw [h]
      exact (ht.mul (continuous_const.mul (hf.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun b => (ha b).le
  simp_rw [ha]
  rw [integral_const_mul,integral_add_right_eq_self (fun b => ‖f b‖) (mixedOffset z t)]
  unfold f
  rw [mixed_profile_mass n u hu,mul_assoc]

theorem mixed_shape_integrable (n : ℕ) (hn : 1 ≤ n) : Integrable (mixedShape n) := by
  apply integrable_inv_one_add_sq.mono'
  · unfold mixedShape
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply Filter.Eventually.of_forall
  intro x
  have he : ‖1+(x:ℂ)*Complex.I‖^2 = 1+x^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  have hd : 1 ≤ ‖1+(x:ℂ)*Complex.I‖ := by
    nlinarith [norm_nonneg (1+(x:ℂ)*Complex.I)]
  have h := pow_le_pow_right₀ hd (show 2 ≤ n+1 by omega)
  rw [he] at h
  simp only [mixedShape,Real.norm_of_nonneg (show 0 ≤ 1 / ‖1+(x:ℂ)*Complex.I‖^(n+1) by positivity)]
  exact (one_div_le_one_div_of_le (by positivity) h).trans_eq (one_div _)

end QuadraticTwists.Hilbert.Hecke
