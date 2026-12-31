import Manin.NarrowIdele
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! Lemma 8.1. The finite part of the idèle norm. The value group uses
the negative of the order, so a uniformizer contributes the inverse norm. -/

namespace Manin

open NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem localVal_inv (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) = 1 := by
  have he : x.val.2 v * x.inv.2 v = 1 :=
    congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv
  rw [← map_mul, he, map_one]

private noncomputable def localVal (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K)) :
    Multiplicative ℤ :=
  WithZero.unzero (left_ne_zero_of_mul ((localVal_inv x v).trans_ne one_ne_zero))

private theorem coe_localVal (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K)) :
    (localVal x v : WithZero (Multiplicative ℤ)) = Valued.v (x.val.2 v) :=
  WithZero.coe_unzero _

private noncomputable def finiteFactor (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ) ^ (localVal x v).toAdd

private theorem finiteFactor_one (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K))
    (h : Valued.v (x.val.2 v) = 1) : finiteFactor x v = 1 := by
  have hv : localVal x v = 1 := WithZero.coe_inj.mp ((coe_localVal x v).trans h)
  rw [finiteFactor, hv, toAdd_one, zpow_zero]

/-- The idèle and its inverse are both integral away from finitely many primes. -/
private theorem finiteFactor_support (x : NarrowIdele K) :
    (Function.mulSupport (finiteFactor x)).Finite := by
  change ∀ᶠ v in cofinite, finiteFactor x v = 1
  filter_upwards [x.val.2.property, x.inv.2.property] with v hv hi
  apply finiteFactor_one
  change Valued.v (x.inv.2 v) ≤ 1 at hi
  refine le_antisymm hv ?_
  calc
    1 = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := (localVal_inv x v).symm
    _ ≤ Valued.v (x.val.2 v) * 1 := mul_le_mul_left' hi _
    _ = Valued.v (x.val.2 v) := mul_one _

private theorem normPrime_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))

/-- The normalized local absolute values multiplied over all finite places. -/
noncomputable def unitaryFiniteNorm (x : NarrowIdele K) : ℝ :=
  ∏ᶠ v, finiteFactor x v

theorem unitaryFiniteNorm_pos (x : NarrowIdele K) : 0 < unitaryFiniteNorm x := by
  rw [unitaryFiniteNorm, finprod_eq_prod _ (finiteFactor_support x)]
  exact Finset.prod_pos fun v _ => zpow_pos (normPrime_pos v) _

theorem unitaryFiniteNorm_mul (x y : NarrowIdele K) :
    unitaryFiniteNorm (x * y) = unitaryFiniteNorm x * unitaryFiniteNorm y := by
  unfold unitaryFiniteNorm
  rw [← finprod_mul_distrib (finiteFactor_support x) (finiteFactor_support y)]
  apply finprod_congr
  intro v
  have hv : localVal (x * y) v = localVal x v * localVal y v := by
    apply WithZero.coe_inj.mp
    rw [WithZero.coe_mul, coe_localVal, coe_localVal, coe_localVal, ← map_mul]
    rfl
  unfold finiteFactor
  rw [hv, toAdd_mul, zpow_add₀ (normPrime_pos v).ne']

theorem unitaryFiniteNorm_one (x : NarrowIdele K) (h : x.val.2 = 1) :
    unitaryFiniteNorm x = 1 := by
  have he : finiteFactor x = fun _ => 1 := by
    funext v
    apply finiteFactor_one
    rw [h]
    exact map_one _
  rw [unitaryFiniteNorm, he, finprod_one]

theorem unitaryFiniteNorm_uniformizer {q : (Ideal (𝓞 K))⁰} {P : PrimeAway q}
    {x : NarrowIdele K} (h : NarrowUniformizer P x) :
    unitaryFiniteNorm x = (idealNorm (primeToIdealOfPrime P))⁻¹ := by
  have hv : localVal x (narrowPlace P) = Multiplicative.ofAdd (-1 : ℤ) :=
    WithZero.coe_inj.mp ((coe_localVal x _).trans h.2.1)
  rw [unitaryFiniteNorm, finprod_eq_single _ (narrowPlace P), finiteFactor, hv,
    toAdd_ofAdd, zpow_neg_one]
  · rfl
  · intro v hn
    apply finiteFactor_one
    rw [h.2.2 v hn, map_one]

/-- Agreement with Mathlib's normalized finite absolute values on K. -/
theorem unitaryFiniteNorm_principal (a : Kˣ) :
    unitaryFiniteNorm (narrowDiagonal K a) = ∏ᶠ w : FinitePlace K, w (a : K) := by
  rw [unitaryFiniteNorm, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  apply finprod_congr
  intro v
  rw [HeightOneSpectrum.equivHeightOneSpectrum_symm_apply]
  change _ = ((WithZeroMulInt.toNNReal (RingOfIntegers.HeightOneSpectrum.absNorm_ne_zero v)
    (Valued.v ((narrowDiagonal K a).val.2 v)) : NNReal) : ℝ)
  rw [WithZeroMulInt.toNNReal_neg_apply _
    (left_ne_zero_of_mul ((localVal_inv (narrowDiagonal K a) v).trans_ne one_ne_zero)),
    NNReal.coe_zpow, NNReal.coe_natCast]
  rfl

end Manin
