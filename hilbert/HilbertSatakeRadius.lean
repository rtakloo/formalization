import HilbertJointWeights

/-! §23. The uniform radius of the approximants over the full
tempered Satake circle, including the repeated-root endpoints. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped ComplexConjugate

def satakeRadius (q : ℝ) := 2 * Real.sqrt q / (q+1)

theorem satake_radius {q : ℝ} (hq : 1 < q) :
    0 ≤ satakeRadius q ∧ satakeRadius q < 1 := by
  have hp : 0 < q := zero_lt_one.trans hq
  unfold satakeRadius
  refine ⟨by positivity,?_⟩
  rw [div_lt_one (by positivity)]
  have he : 1 < Real.sqrt q := by
    rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _),one_pow,Real.sq_sqrt hp.le]
    exact hq
  nlinarith [Real.sq_sqrt hp.le,sq_pos_of_pos (sub_pos.mpr he)]

theorem real_satake_parameter {q : ℝ} (hq : 1 < q) (α β : ℂ)
    (ha : ‖α‖ = 1) (hm : α*β = 1) :
    ∃ x : ℝ, |x| ≤ satakeRadius q ∧
      (α+β) * (Real.sqrt q:ℂ)⁻¹ = (1+(q:ℂ)⁻¹) * (x:ℂ) := by
  have hp : 0 < q := zero_lt_one.trans hq
  have he : β = conj α := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num : ‖α‖ ≠ 0))
    rw [hm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    simp
  refine ⟨satakeRadius q * α.re,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (satake_radius hq).1]
    exact mul_le_of_le_one_right (satake_radius hq).1 ((Complex.abs_re_le_norm α).trans_eq ha)
  rw [he,Complex.add_conj]
  have e : (2 * α.re) * (Real.sqrt q)⁻¹ = (1+q⁻¹) * (satakeRadius q * α.re) := by
    unfold satakeRadius
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    nlinarith [congrArg (fun z => (2:ℝ)*α.re*z) (Real.sq_sqrt hp.le)]
  exact_mod_cast e

end QuadraticTwists.Hilbert.Hecke
