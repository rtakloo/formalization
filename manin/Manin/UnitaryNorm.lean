import Manin.UnitaryArch
import Manin.UnitaryFinite
import Manin.UnitaryWeights
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! The normalized idèle module, with the product formula and the local
convention for the ideal series of Lemma 8.1. -/

namespace Manin

open NumberField
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryNorm (x : NarrowIdele K) : ℝ :=
  unitaryArchNorm x * unitaryFiniteNorm x

theorem unitaryNorm_pos (x : NarrowIdele K) : 0 < unitaryNorm x :=
  mul_pos (unitaryArchNorm_pos x) (unitaryFiniteNorm_pos x)

theorem unitaryNorm_mul (x y : NarrowIdele K) :
    unitaryNorm (x * y) = unitaryNorm x * unitaryNorm y := by
  unfold unitaryNorm
  rw [unitaryArchNorm_mul, unitaryFiniteNorm_mul, mul_mul_mul_comm]

theorem unitaryNorm_arch (K : Type) [Field K] [NumberField K] (t : ℝ) :
    unitaryNorm (unitaryArch K t) = Real.exp (Module.finrank ℚ K * t) := by
  rw [unitaryNorm, unitaryArchNorm_arch, unitaryFiniteNorm_one _ (unitaryArch_finite K t), mul_one]

theorem unitaryNorm_principal (a : Kˣ) : unitaryNorm (narrowDiagonal K a) = 1 := by
  rw [unitaryNorm, unitaryFiniteNorm_principal]
  change mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K
    (algebraMap K (InfiniteAdeleRing K) (a : K))) * _ = 1
  rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, mixedEmbedding.norm_apply]
  simp only [mixedEmbedding.normAtPlace_apply]
  exact prod_abs_eq_one a.ne_zero

theorem unitaryNorm_uniformizer {P : PrimeAway q} {x : NarrowIdele K}
    (h : NarrowUniformizer P x) : unitaryNorm x = (idealNorm (primeToIdealOfPrime P))⁻¹ := by
  rw [unitaryNorm, unitaryFiniteNorm_uniformizer h, unitaryArchNorm, h.1, map_one, map_one, one_mul]

theorem unitaryNorm_ideal (I : PrimeToIdeal q) :
    unitaryNorm (unitaryIdealIdele I) = (idealNorm I)⁻¹ := by
  have hm : IdealMultiplicative (fun J : PrimeToIdeal q => unitaryNorm (unitaryIdealIdele J)) := by
    constructor
    · intro J hJ
      dsimp only
      rw [unitaryIdealIdele_multiplicative.1 J hJ]
      simpa only [map_one] using unitaryNorm_principal (1 : Kˣ)
    · intro A B C h
      dsimp only
      rw [unitaryIdealIdele_multiplicative.2 A B C h, unitaryNorm_mul]
  rw [idealMultiplicative_eq_prod hm I, idealMultiplicative_eq_prod idealNorm_multiplicative I]
  simp only [unitaryIdealIdele_prime, unitaryNorm_uniformizer (narrow_uniformizer_exists _).choose_spec,
    Finsupp.prod, inv_pow, Finset.prod_inv_distrib]

end Manin
