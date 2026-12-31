import Manin.UnitaryConjugate
import Mathlib.Data.Real.Sign

/-! A09. Archimedean Gaussian tests with parity and angular polynomials.
The radial twists are parameters of the character, while the test functions
cancel its sign and circle components. -/

namespace Manin

open NumberField InfinitePlace InfinitePlace.Completion
open scoped ComplexConjugate Classical

structure UnitaryArchData (K : Type) [Field K] [NumberField K] where
  parity : {v : InfinitePlace K // IsReal v} → Bool
  realShift : {v : InfinitePlace K // IsReal v} → ℝ
  angular : {v : InfinitePlace K // IsComplex v} → ℤ
  complexShift : {v : InfinitePlace K // IsComplex v} → ℝ

noncomputable def unitaryRealGaussian (δ : Bool) (x : ℝ) : ℂ :=
  (x : ℂ) ^ δ.toNat * (Real.exp (-Real.pi * x ^ 2) : ℂ)

noncomputable def unitaryComplexGaussian (m : ℤ) (z : ℂ) : ℂ :=
  conj z ^ m.toNat * z ^ (-m).toNat * (Real.exp (-2 * Real.pi * ‖z‖ ^ 2) : ℂ)

theorem unitary_real_phase (δ : Bool) (x : ℝ) :
    (Real.sign x : ℂ) ^ δ.toNat * unitaryRealGaussian δ x =
      ((|x| : ℝ) : ℂ) ^ δ.toNat * (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
  have h : Real.sign x * x = |x| := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [Real.sign_of_neg h, neg_one_mul, abs_of_neg h]
    · simp
    · rw [Real.sign_of_pos h, one_mul, abs_of_pos h]
  rw [unitaryRealGaussian, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, h]

theorem unitary_complex_phase (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (z / (‖z‖ : ℂ)) ^ m * unitaryComplexGaussian m z =
      (‖z‖ : ℂ) ^ m.natAbs * (Real.exp (-2 * Real.pi * ‖z‖ ^ 2) : ℂ) := by
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hp : z / (‖z‖ : ℂ) * conj z = ‖z‖ := by
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      sq, mul_div_cancel_right₀ _ hr]
  have hn : (z / (‖z‖ : ℂ))⁻¹ * z = ‖z‖ := by
    rw [inv_div, div_mul_cancel₀ _ hz]
  have he : (z / (‖z‖ : ℂ)) ^ m =
      (z / (‖z‖ : ℂ)) ^ m.toNat * ((z / (‖z‖ : ℂ))⁻¹) ^ (-m).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ (div_ne_zero hz hr)]
    rw [← sub_eq_add_neg, Int.toNat_sub_toNat_neg]
  rw [unitaryComplexGaussian, ← mul_assoc, he, mul_mul_mul_comm, ← mul_pow, ← mul_pow,
    hp, hn, ← pow_add, Int.toNat_add_toNat_neg_eq_natAbs]

variable {K : Type} [Field K] [NumberField K]

noncomputable def unitaryGaussian (d : UnitaryArchData K) (x : InfiniteAdeleRing K) : ℂ :=
  (∏ v, unitaryRealGaussian (d.parity v) ((InfiniteAdeleRing.ringEquiv_mixedSpace K x).1 v)) *
  (∏ v, unitaryComplexGaussian (d.angular v) ((InfiniteAdeleRing.ringEquiv_mixedSpace K x).2 v))

theorem unitaryGaussian_continuous (d : UnitaryArchData K) : Continuous (unitaryGaussian d) := by
  unfold unitaryGaussian
  refine Continuous.mul (continuous_finset_prod _ fun v _ => ?_)
    (continuous_finset_prod _ fun v _ => ?_)
  · have h : Continuous (fun x : InfiniteAdeleRing K =>
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x).1 v) :=
      (isometry_extensionEmbedding_of_isReal v.2).continuous.comp
        (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)
    exact (show Continuous (unitaryRealGaussian (d.parity v)) by
      unfold unitaryRealGaussian
      fun_prop).comp h
  · have h : Continuous (fun x : InfiniteAdeleRing K =>
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x).2 v) :=
      (isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)
    exact (show Continuous (unitaryComplexGaussian (d.angular v)) by
      unfold unitaryComplexGaussian
      refine Continuous.mul (Continuous.mul (Complex.continuous_conj.pow _) (continuous_id.pow _)) ?_
      fun_prop).comp h

theorem unitaryGaussian_one_ne (d : UnitaryArchData K) : unitaryGaussian d 1 ≠ 0 := by
  rw [unitaryGaussian, map_one]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => by
      simp [unitaryRealGaussian, Real.exp_ne_zero]
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => by
      simp [unitaryComplexGaussian, Real.exp_ne_zero]

end Manin
