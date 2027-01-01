import Manin.HomLocalProduct
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! Proposition 13.1, local measures. The archimedean measure with twice planar
Lebesgue measure at complex places, and the covolume of the ring of integers. -/
namespace Manin
open MeasureTheory NumberField NumberField.InfinitePlace
open scoped NumberField ENNReal

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- Lebesgue measure at the real places and twice planar Lebesgue measure at the
complex places, on the product of the archimedean completions. -/
noncomputable def homLocalInfinityMeasure : Measure (mixedEmbedding.mixedSpace K) :=
  (Measure.pi fun _ : {w : InfinitePlace K // IsReal w} => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} =>
      (2 : ℝ≥0∞) • (volume : Measure ℂ))

open scoped Classical in
/-- The archimedean measure is 2 to the number of complex places times the volume. -/
theorem hom_local_infinity_measure :
    homLocalInfinityMeasure K = (2 : ℝ≥0∞) ^ nrComplexPlaces K • volume := by
  haveI : ((2 : ℝ≥0∞) • (volume : Measure ℂ)).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ two_ne_zero ENNReal.ofNat_ne_top
  have h : (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} =>
      (2 : ℝ≥0∞) • (volume : Measure ℂ)) = (2 : ℝ≥0∞) ^ nrComplexPlaces K • volume := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, volume_pi_pi, smul_eq_mul, nrComplexPlaces, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    rfl
  rw [homLocalInfinityMeasure]
  refine Measure.prod_eq fun s t _ _ => ?_
  rw [h, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  congr 1
  exact Measure.prod_prod s t

open scoped Classical in
/-- For the archimedean measure with twice planar Lebesgue measure at complex places the
covolume of the ring of integers is the square root of the absolute discriminant. -/
theorem hom_local_infinity_covolume :
    ZLattice.covolume (mixedEmbedding.integerLattice K) (homLocalInfinityMeasure K) =
      √|(discr K : ℝ)| := by
  have h2 : (2 : ℝ≥0∞) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : (2 : ℝ≥0∞) ^ nrComplexPlaces K ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hom_local_infinity_measure]
  haveI : ((2 : ℝ≥0∞) ^ nrComplexPlaces K •
      (volume : Measure (mixedEmbedding.mixedSpace K))).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ h2 h3
  have hF := mixedEmbedding.fundamentalDomain_integerLattice K
  have h := mixedEmbedding.covolume_integerLattice K
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF] at h
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (hF.mono Measure.smul_absolutelyContinuous), measureReal_def, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def, h, ← mul_assoc, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

open scoped Classical in
/-- The covolume at infinity times the product of the finite local volumes is one. This is only
an identity of numbers. It does not compute the volume of the adele quotient. -/
theorem hom_local_volume_one :
    ZLattice.covolume (mixedEmbedding.integerLattice K) (homLocalInfinityMeasure K) *
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), homLocalVolume v = 1 := by
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h := hom_local_volume_product (K := K) 1
  simp only [pow_one] at h
  rw [hom_local_infinity_covolume, h, Real.sqrt_eq_rpow, ← Real.rpow_add hd, Nat.cast_one,
    neg_div, add_neg_cancel, Real.rpow_zero]

end Manin
