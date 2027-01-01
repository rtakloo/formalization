import Manin.HomLocalProduct
import Manin.PrimeFibers
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Proposition 13.1, local measures. The comparison of the two normalizations of a product
measure for infinite products of local volumes, where infinitely many factors differ from
one. The two products converge together and differ by the single factor |disc|^(-n/2). -/
namespace Manin
open IsDedekindDomain NumberField Filter Function
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K]

/-- Every finite set of places containing those of the different has the same product of
the local factors. -/
theorem hom_local_volume_partial (n : ℕ) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : hom_local_exponent_finite.toFinset ⊆ S) :
    ∏ v ∈ S, homLocalVolume v ^ n = |(discr K : ℝ)| ^ (-(n : ℝ) / 2) := by
  rw [← hom_local_volume_product]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => hS ?_).symm
  rw [Set.Finite.mem_toFinset]
  refine fun h0 => hv ?_
  change homLocalVolume v ^ n = 1
  rw [homLocalVolume, h0, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_pow]

/-- The discriminant factor is nonzero. -/
theorem hom_local_factor_ne_zero (n : ℕ) : |(discr K : ℝ)| ^ (-(n : ℝ) / 2) ≠ 0 :=
  (Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K)) _).ne'

/-- Partial products along any finite sets of places that eventually contain each finite set.
The products with and without the local factors N(d_v)^(-n/2) converge together, and the
limits differ by |disc|^(-n/2). No absolute convergence is assumed. -/
theorem hom_local_convention_tendsto (n : ℕ) {A : Type*} {l : Filter A}
    {S : A → Finset (HeightOneSpectrum (𝓞 K))} (hS : Tendsto S l atTop)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) (P : ℝ) :
    Tendsto (fun i => ∏ v ∈ S i, homLocalVolume v ^ n * c v) l
      (𝓝 (|(discr K : ℝ)| ^ (-(n : ℝ) / 2) * P)) ↔
        Tendsto (fun i => ∏ v ∈ S i, c v) l (𝓝 P) := by
  have hD := hom_local_factor_ne_zero (K := K) n
  have he : (fun i => ∏ v ∈ S i, homLocalVolume v ^ n * c v) =ᶠ[l]
      fun i => |(discr K : ℝ)| ^ (-(n : ℝ) / 2) * ∏ v ∈ S i, c v := by
    filter_upwards [hS.eventually (eventually_ge_atTop hom_local_exponent_finite.toFinset)]
      with i hi
    rw [Finset.prod_mul_distrib, hom_local_volume_partial n hi]
  rw [tendsto_congr' he]
  refine ⟨fun h => ?_, fun h => h.const_mul _⟩
  have h1 := h.const_mul (|(discr K : ℝ)| ^ (-(n : ℝ) / 2))⁻¹
  simpa only [inv_mul_cancel_left₀ hD] using h1

/-- The infinite products in the two normalizations converge together, and the self-dual one
is |disc|^(-n/2) times the one with mass one on the local integers. -/
theorem hom_local_convention_hasProd (n : ℕ) (c : HeightOneSpectrum (𝓞 K) → ℝ) (P : ℝ) :
    HasProd (fun v => homLocalVolume v ^ n * c v) (|(discr K : ℝ)| ^ (-(n : ℝ) / 2) * P) ↔
      HasProd c P :=
  hom_local_convention_tendsto n tendsto_id c P

/-- Convergence does not depend on the normalization. -/
theorem hom_local_convention_multipliable (n : ℕ) (c : HeightOneSpectrum (𝓞 K) → ℝ) :
    Multipliable (fun v => homLocalVolume v ^ n * c v) ↔ Multipliable c := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨(|(discr K : ℝ)| ^ (-(n : ℝ) / 2))⁻¹ * P, ?_⟩
    rw [← hom_local_convention_hasProd n, mul_inv_cancel_left₀ (hom_local_factor_ne_zero n)]
    exact hP
  · rintro ⟨P, hP⟩
    exact ⟨_, (hom_local_convention_hasProd n c P).mpr hP⟩

/-- The values of the infinite products in the two normalizations. -/
theorem hom_local_convention_tprod (n : ℕ) {c : HeightOneSpectrum (𝓞 K) → ℝ}
    (hc : Multipliable c) : ∏' v, homLocalVolume v ^ n * c v =
      |(discr K : ℝ)| ^ (-(n : ℝ) / 2) * ∏' v, c v :=
  ((hom_local_convention_hasProd n c _).mpr hc.hasProd).tprod_eq

/-- Local factors in dimensions m and k give the discriminant factor of dimension m + k
once. Only the product of the two families is assumed to converge. -/
theorem hom_local_convention_pair (m k : ℕ) (c b : HeightOneSpectrum (𝓞 K) → ℝ) (P : ℝ) :
    HasProd (fun v => (homLocalVolume v ^ m * c v) * (homLocalVolume v ^ k * b v))
      (|(discr K : ℝ)| ^ (-((m + k : ℕ) : ℝ) / 2) * P) ↔ HasProd (fun v => c v * b v) P := by
  have h : (fun v => (homLocalVolume v ^ m * c v) * (homLocalVolume v ^ k * b v)) =
      fun v => homLocalVolume v ^ (m + k) * (c v * b v) := by
    funext v
    rw [pow_add, mul_mul_mul_comm]
  rw [h]
  exact hom_local_convention_hasProd (m + k) _ P

/-- Two families that converge separately, in dimensions m and k. -/
theorem hom_local_convention_pair_hasProd (m k : ℕ) {c b : HeightOneSpectrum (𝓞 K) → ℝ}
    {P Q : ℝ} (hc : HasProd c P) (hb : HasProd b Q) :
    HasProd (fun v => homLocalVolume v ^ (m + k) * (c v * b v))
      ((|(discr K : ℝ)| ^ (-(m : ℝ) / 2) * P) * (|(discr K : ℝ)| ^ (-(k : ℝ) / 2) * Q)) := by
  have h := ((hom_local_convention_hasProd m c P).mpr hc).mul
    ((hom_local_convention_hasProd k b Q).mpr hb)
  refine h.congr_fun fun v => ?_
  rw [pow_add, mul_mul_mul_comm]

/-- The series of N(v)^(-2) over the finite places converges. -/
theorem hom_local_summable_sq : Summable fun v : HeightOneSpectrum (𝓞 K) =>
    ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹ := by
  have h := summable_comp_bounded_fibers (p := rationalPrimeBelow (K := K))
    (primeFiber_encard_le_finrank (V := id) injective_id)
    (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) (fun n => by positivity)
    (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) h
  have hp : (0 : ℝ) < rationalPrimeBelow v := Nat.cast_pos.mpr (rationalPrimeBelow_prime v).pos
  exact inv_anti₀ (pow_pos hp 2) (pow_le_pow_left₀ hp.le (rationalPrimeBelow_le_absNorm v) 2)

/-- The local factors 1 - N(v)^(-2) lie strictly between zero and one at every place. -/
theorem hom_local_sl_factor (v : HeightOneSpectrum (𝓞 K)) :
    0 < 1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹ ∧
      1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹ < 1 := by
  have h : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v
  have h1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := one_lt_pow₀ h two_ne_zero
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h1),
    sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans h1))⟩

/-- The hypotheses of the comparison hold for the factors 1 - N(v)^(-2), none of which is one.
The product is positive. In dimension three the self-dual product is |disc|^(-3/2) times it.
The factors are not identified here with volumes of a group such as SL_2(O_v). -/
theorem hom_local_sl_product : ∃ P : ℝ, 0 < P ∧
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => 1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹) P ∧
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      homLocalVolume v ^ 3 * (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹))
        (|(discr K : ℝ)| ^ (-(3 : ℝ) / 2) * P) := by
  have hs : Summable fun v : HeightOneSpectrum (𝓞 K) =>
      Real.log (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable (hom_local_summable_sq (K := K)).neg
  have h := Real.hasProd_of_hasSum_log (fun v => (hom_local_sl_factor v).1) hs.hasSum
  exact ⟨_, Real.exp_pos _, h, by exact_mod_cast (hom_local_convention_hasProd 3 _ _).mpr h⟩

end Manin
