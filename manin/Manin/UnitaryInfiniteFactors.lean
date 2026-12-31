import Manin.UnitaryInfinity
import Manin.UnitaryGlobal

/-! A23. Split the infinite test and matched character into the local
Mellin factors with the multiplicities of the infinite absolute values. -/

namespace Manin

open NumberField InfinitePlace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

noncomputable def unitaryRealFactor (δ : Bool) (t : ℝ) (s : ℂ) (x : ℝˣ) : ℂ :=
  (Real.sign x.val : ℂ) ^ δ.toNat * unitaryRealGaussian δ x.val *
    ((|x.val| : ℝ) : ℂ) ^ (s + Complex.I * t)

noncomputable def unitaryComplexFactor (m : ℤ) (t : ℝ) (s : ℂ) (x : ℂˣ) : ℂ :=
  (x.val / (‖x.val‖ : ℂ)) ^ m * unitaryComplexGaussian m x.val *
    ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t)

private theorem infinite_norm (a : UnitaryInfinity K) :
    unitaryNorm (unitaryInfinityIn K a) =
      (∏ i, |(a.1 i).val|) * ∏ j, ‖(a.2 j).val‖ ^ 2 := by
  rw [unitaryNorm, unitaryFiniteNorm_one _ (unitaryInfinityIn_finite a), mul_one,
    unitaryArchNorm, unitaryInfinityIn_mixed, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [mult_isReal i, pow_one, mixedEmbedding.normAtPlace_apply_of_isReal i.property,
      Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [mult_isComplex j, mixedEmbedding.normAtPlace_apply_of_isComplex j.property]

private theorem factor_prod {ι : Type} [Fintype ι] (s : ℂ) (g p : ι → ℂ) (t r : ι → ℝ)
    (hr : ∀ i, 0 < r i) :
    (∏ i, g i) * ((∏ i, p i * (r i : ℂ) ^ (Complex.I * t i)) *
      ((∏ i, r i : ℝ) : ℂ) ^ s) =
      ∏ i, p i * g i * (r i : ℂ) ^ (s + Complex.I * t i) := by
  classical
  have hc (T : Finset ι) : ((∏ i ∈ T, r i : ℝ) : ℂ) ^ s = ∏ i ∈ T, (r i : ℂ) ^ s := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (hr i).le
          (Finset.prod_nonneg (fun j _ => (hr j).le)), ih]
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hr i).ne')]
  ac_rfl

theorem unitaryInfinity_factors {χ : NarrowIdele K →* ℂ} {d : UnitaryArchData K}
    (hd : UnitaryMatches χ d) (s : ℂ) (a : UnitaryInfinity K) :
    unitaryGaussian d (unitaryInfinityIn K a).val.1 *
        (χ (unitaryInfinityIn K a) * (unitaryNorm (unitaryInfinityIn K a) : ℂ) ^ s) =
      (∏ i, unitaryRealFactor (d.parity i) (d.realShift i) s (a.1 i)) *
        ∏ j, unitaryComplexFactor (d.angular j) (d.complexShift j) s (a.2 j) := by
  have h := hd _ (unitaryInfinityIn_finite a)
  simp only [unitaryInfinityIn_mixed] at h
  have hr (i) : 0 < |(a.1 i).val| := abs_pos.mpr (a.1 i).ne_zero
  have hc (j) : 0 < ‖(a.2 j).val‖ ^ 2 := pow_pos (norm_pos_iff.mpr (a.2 j).ne_zero) _
  rw [unitaryGaussian, unitaryInfinityIn_mixed, h, infinite_norm, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Finset.prod_nonneg (fun i _ => (hr i).le))
      (Finset.prod_nonneg (fun j _ => (hc j).le))]
  rw [mul_mul_mul_comm (∏ i, (Real.sign (a.1 i).val : ℂ) ^ (d.parity i).toNat *
    ((|(a.1 i).val| : ℝ) : ℂ) ^ (Complex.I * d.realShift i)), mul_mul_mul_comm]
  exact congrArg₂ (· * ·)
    (factor_prod s (fun i => unitaryRealGaussian (d.parity i) (a.1 i).val)
      (fun i => (Real.sign (a.1 i).val : ℂ) ^ (d.parity i).toNat)
      d.realShift _ hr)
    (factor_prod s (fun j => unitaryComplexGaussian (d.angular j) (a.2 j).val)
      (fun j => ((a.2 j).val / (‖(a.2 j).val‖ : ℂ)) ^ d.angular j)
      d.complexShift _ hc)

end Manin
