import Manin.HomLocalDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.NumberField.FinitePlaces

/-! Proposition 13.1, local measures. Factor the discriminant over the finite
places and compare the two normalizations of the product measure. -/
namespace Manin
open IsDedekindDomain NumberField Function
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The exponent of a finite place in the different of the number field over the rationals. -/
noncomputable def homLocalExponent (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors

/-- The local volume N(d_v)^(-1/2), a number attached to the finite place v. -/
noncomputable def homLocalVolume (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ) ^ (-(homLocalExponent v : ℝ) / 2)

/-- The norm of a finite place is a positive real number. -/
theorem hom_local_place_pos (v : HeightOneSpectrum (𝓞 K)) :
    (0 : ℝ) < Ideal.absNorm v.asIdeal :=
  zero_lt_one.trans (by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v)

/-- Each local volume is positive. -/
theorem hom_local_volume_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < homLocalVolume v :=
  Real.rpow_pos_of_pos (hom_local_place_pos v) _

/-- The different has exponent zero at all but finitely many finite places. -/
theorem hom_local_exponent_finite :
    {v : HeightOneSpectrum (𝓞 K) | homLocalExponent v ≠ 0}.Finite := by
  classical
  have h := Associates.finite_factors (hom_local_different_ne_zero K)
  rw [Filter.eventually_cofinite] at h
  exact h.subset fun v hv => fun h0 => hv (by exact_mod_cast h0)

/-- All but finitely many local volumes are one. -/
theorem hom_local_volume_finite :
    (mulSupport (homLocalVolume : HeightOneSpectrum (𝓞 K) → ℝ)).Finite := by
  refine hom_local_exponent_finite.subset fun v hv h0 => hv ?_
  rw [homLocalVolume, h0, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero]

/-- The product of the local norms of the different is the absolute discriminant. -/
theorem hom_local_discriminant_product :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ^ homLocalExponent v =
      (discr K).natAbs := by
  classical
  have h := hom_local_different_ne_zero K
  rw [← hom_local_different_norm K]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization h]
  have hm := MonoidHom.map_finprod (Ideal.absNorm (S := 𝓞 K)).toMonoidHom
    (Ideal.finite_mulSupport h)
  refine Eq.trans (finprod_congr fun v => ?_) hm.symm
  exact (map_pow (Ideal.absNorm (S := 𝓞 K)) _ _).symm

/-- The product of the n-th powers of the local volumes is |disc|^(-n/2). -/
theorem hom_local_volume_product (n : ℕ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), homLocalVolume v ^ n =
      |(discr K : ℝ)| ^ (-(n : ℝ) / 2) := by
  classical
  have hf := hom_local_exponent_finite (K := K)
  have h1 : (mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      Ideal.absNorm v.asIdeal ^ homLocalExponent v) ⊆ hf.toFinset := by
    intro v hv
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hv (by change _ ^ _ = 1; rw [h0, pow_zero])
  have h2 : (mulSupport fun v : HeightOneSpectrum (𝓞 K) => homLocalVolume v ^ n) ⊆
      hf.toFinset := by
    intro v hv
    rw [Set.Finite.coe_toFinset]
    refine fun h0 => hv ?_
    change homLocalVolume v ^ n = 1
    rw [homLocalVolume, h0, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_pow]
  have h := hom_local_discriminant_product (K := K)
  rw [finprod_eq_prod_of_mulSupport_subset _ h1] at h
  have hr : |(discr K : ℝ)| = ∏ v ∈ hf.toFinset,
      (Ideal.absNorm v.asIdeal : ℝ) ^ homLocalExponent v := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, ← h]
    push_cast
    rfl
  rw [finprod_eq_prod_of_mulSupport_subset _ h2, hr, ← Real.finset_prod_rpow]
  · refine Finset.prod_congr rfl fun v _ => ?_
    have hv := (hom_local_place_pos v).le
    rw [homLocalVolume, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hv,
      ← Real.rpow_mul hv]
    congr 1
    ring
  · intro v _
    exact pow_nonneg (hom_local_place_pos v).le _

/-- In dimension m + k the factors of the two dimensions multiply to one factor. -/
theorem hom_local_volume_add (m k : ℕ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), homLocalVolume v ^ m) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), homLocalVolume v ^ k) =
        |(discr K : ℝ)| ^ (-((m + k : ℕ) : ℝ) / 2) := by
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  rw [hom_local_volume_product, hom_local_volume_product, ← Real.rpow_add hd]
  congr 1
  push_cast
  ring

/-- Two equal conventions. Let c v be local volumes computed with mass one on the local
integers, equal to one almost everywhere. An explicit |disc|^(-n/2) times their product is the
product of the volumes c v * N(d_v)^(-n/2), with no further factor. -/
theorem hom_local_convention (n : ℕ) (c : HeightOneSpectrum (𝓞 K) → ℝ)
    (hc : (mulSupport c).Finite) :
    |(discr K : ℝ)| ^ (-(n : ℝ) / 2) * ∏ᶠ v, c v = ∏ᶠ v, homLocalVolume v ^ n * c v := by
  rw [← hom_local_volume_product, finprod_mul_distrib _ hc]
  refine hom_local_volume_finite.subset fun v hv h0 => hv ?_
  change homLocalVolume v ^ n = 1
  rw [h0, one_pow]

/-- Using the explicit factor together with the local factors gives |disc|^(-n), so it agrees
with the single factor |disc|^(-n/2) only when n = 0 or |disc| = 1. -/
theorem hom_local_double_factor (n : ℕ) :
    |(discr K : ℝ)| ^ (-(n : ℝ) / 2) * ∏ᶠ v : HeightOneSpectrum (𝓞 K), homLocalVolume v ^ n =
      |(discr K : ℝ)| ^ (-(n : ℝ) / 2) ↔ n = 0 ∨ |discr K| = 1 := by
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  rw [hom_local_volume_product, mul_eq_left₀ (Real.rpow_pos_of_pos hd _).ne',
    Real.rpow_def_of_pos hd, Real.exp_eq_one_iff, mul_eq_zero, Real.log_eq_zero]
  have h1 : |(discr K : ℝ)| = 0 ∨ |(discr K : ℝ)| = 1 ∨ |(discr K : ℝ)| = -1 ↔
      |discr K| = 1 := by
    rw [← Int.cast_abs] at hd ⊢
    rw [or_iff_right hd.ne', or_iff_left (by linarith)]
    exact_mod_cast Iff.rfl
  have h2 : -(n : ℝ) / 2 = 0 ↔ n = 0 := by
    rw [div_eq_zero_iff, neg_eq_zero, Nat.cast_eq_zero]
    exact or_iff_left two_ne_zero
  rw [h1, h2, or_comm]

end Manin
