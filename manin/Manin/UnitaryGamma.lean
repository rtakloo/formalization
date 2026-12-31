import Manin.UnitaryGaussian
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! A09. Shifted archimedean factors for the Gaussian tests.
The convention at a complex place uses π times Deligne's complex factor. -/

namespace Manin

open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

noncomputable def unitaryGamma (d : UnitaryArchData K) (s : ℂ) : ℂ :=
  (∏ v, Complex.Gammaℝ (s + (d.parity v).toNat + Complex.I * d.realShift v)) *
  (∏ v, (Real.pi : ℂ) *
    Complex.Gammaℂ (s + ((d.angular v).natAbs : ℂ) / 2 + Complex.I * d.complexShift v))

private theorem real_arg_pos {s : ℂ} (hs : 0 < s.re) (δ : Bool) (t : ℝ) :
    0 < (s + δ.toNat + Complex.I * t).re := by
  simp only [Complex.add_re, Complex.natCast_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg _)

private theorem complex_arg_pos {s : ℂ} (hs : 0 < s.re) (m : ℤ) (t : ℝ) :
    0 < (s + (m.natAbs : ℂ) / 2 + Complex.I * t).re := by
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact add_pos_of_pos_of_nonneg hs (div_nonneg (Nat.cast_nonneg _) zero_le_two)

private theorem gammaReal_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))

private theorem gammaComplex_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have h : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    exact add_pos hs one_pos
  rw [show Complex.Gammaℂ = fun z => Complex.Gammaℝ z * Complex.Gammaℝ (z + 1) from
    funext fun z => (Complex.Gammaℝ_mul_Gammaℝ_add_one z).symm]
  exact (gammaReal_diff hs).mul ((gammaReal_diff h).comp (f := fun z : ℂ => z + 1) s
    (show DifferentiableAt ℂ (fun z => z + 1) s by fun_prop))

theorem unitaryGamma_diff (d : UnitaryArchData K) :
    DifferentiableOn ℂ (unitaryGamma d) {s : ℂ | 0 < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  unfold unitaryGamma
  apply DifferentiableAt.mul
  · apply DifferentiableAt.finset_prod
    intro v _
    exact (gammaReal_diff (real_arg_pos hs (d.parity v) (d.realShift v))).comp s
      (show DifferentiableAt ℂ (fun z => z + (d.parity v).toNat + Complex.I * d.realShift v) s by
        fun_prop)
  · apply DifferentiableAt.finset_prod
    intro v _
    apply (differentiableAt_const _).mul
    exact (gammaComplex_diff (complex_arg_pos hs (d.angular v) (d.complexShift v))).comp s
      (show DifferentiableAt ℂ (fun z =>
        z + ((d.angular v).natAbs : ℂ) / 2 + Complex.I * d.complexShift v) s by fun_prop)

theorem unitaryGamma_ne (d : UnitaryArchData K) {s : ℂ} (hs : 0 < s.re) :
    unitaryGamma d s ≠ 0 := by
  unfold unitaryGamma
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Complex.Gammaℝ_ne_zero_of_re_pos (real_arg_pos hs (d.parity v) (d.realShift v))
  · refine Finset.prod_ne_zero_iff.mpr fun v _ =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    have h := complex_arg_pos hs (d.angular v) (d.complexShift v)
    refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h)
      (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    rw [Complex.add_re, Complex.one_re]
    exact add_pos h one_pos

end Manin
