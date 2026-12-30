import Manin.ArithmeticRows

/-! §3. An injective enumeration of finite primes escapes every bounded
norm window. The reference error of order q to the power -2 fits the
weaker error scale used for first contacts. -/

namespace Manin

open IsDedekindDomain Filter Topology Asymptotics
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V)

include hV in
theorem finite_placeNorm_le (B : ℝ) : {i | placeNorm V i ≤ B}.Finite := by
  have hf := Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊B⌋₊
  have hi : Function.Injective (fun i => (V i).asIdeal) :=
    fun _ _ h => hV (HeightOneSpectrum.ext h)
  exact (hf.preimage hi.injOn).subset fun i h => Nat.le_floor h

include hV in
theorem tendsto_placeNorm : Tendsto (placeNorm V) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  rw [← Nat.cofinite_eq_atTop]
  exact (finite_placeNorm_le hV B).eventually_cofinite_nmem.mono fun _ h =>
    le_of_not_ge h

include hV in
theorem tendsto_inv_placeNorm :
    Tendsto (fun i => (placeNorm V i)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_placeNorm hV)

include hV in
theorem summable_inv_placeNorm_sq : Summable (fun i => (placeNorm V i)⁻¹ ^ 2) :=
  summable_residue_inv_sq (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV)

theorem inv_placeNorm_sq_le_rpow (V : ℕ → HeightOneSpectrum (𝓞 K)) (i : ℕ) :
    (placeNorm V i)⁻¹ ^ 2 ≤ placeNorm V i ^ (-(1 + (1 / 2 : ℝ))) := by
  have hq := (one_lt_placeNorm V i).le
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hq)]
  exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

theorem isBigO_placeNorm_of_inv_sq {G : Type*} [Norm G] {e : ℕ → G}
    (h : e =O[atTop] (fun i => (placeNorm V i)⁻¹ ^ 2)) :
    e =O[atTop] (fun i => placeNorm V i ^ (-(1 + (1 / 2 : ℝ)))) := by
  refine h.trans (isBigO_of_le atTop fun i => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (Real.rpow_nonneg (zero_le_one.trans (one_lt_placeNorm V i).le) _)]
  exact inv_placeNorm_sq_le_rpow V i

end Manin
