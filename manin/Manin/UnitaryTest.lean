import Manin.UnitaryLocal
import Manin.UnitaryGaussian

/-! A09. A pure tensor on the adèles. At an omitted prime restrict
to units and cancel the local character. At all other finite places use
the characteristic function of the integers. -/

namespace Manin

open NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryLocalTest (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) : ℂ :=
  if v.asIdeal ∣ q.val then
    if h : Valued.v x = 1 then
      (χ (unitaryLocal v (Units.mk0 x (by
        intro he
        rw [he, map_zero] at h
        exact zero_ne_one h))))⁻¹
    else 0
  else if x ∈ v.adicCompletionIntegers K then 1 else 0

theorem unitary_test_unit (χ : NarrowIdele K →* ℂ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ q.val) (x : (v.adicCompletion K)ˣ) (hx : Valued.v x.val = 1) :
    unitaryLocalTest q χ v x.val * χ (unitaryLocal v x) = 1 := by
  rw [unitaryLocalTest, if_pos hv, dif_pos hx]
  have he (h : x.val ≠ 0) : Units.mk0 x.val h = x := Units.ext rfl
  rw [he, inv_mul_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit _).map χ))]

theorem unitary_test_away (χ : NarrowIdele K →* ℂ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ q.val) (x : v.adicCompletion K) :
    unitaryLocalTest q χ v x = if x ∈ v.adicCompletionIntegers K then 1 else 0 := by
  rw [unitaryLocalTest, if_neg hv]

theorem unitary_test_conductor {χ : NarrowIdele K →* ℂ}
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : (v.adicCompletion K)ˣ, Valued.v u.val = 1 →
      Valued.v (u.val - 1) ≤ Multiplicative.ofAdd (-(n : ℤ)) →
      ∀ x : v.adicCompletion K, unitaryLocalTest q χ v (u.val * x) = unitaryLocalTest q χ v x := by
  obtain ⟨n, hn', he⟩ := unitaryLocal_conductor v hc hn
  refine ⟨n, hn', fun u hu hd x => ?_⟩
  have hm : Valued.v (u.val * x) = Valued.v x := by rw [map_mul, hu, one_mul]
  by_cases hv : v.asIdeal ∣ q.val
  · by_cases hx : Valued.v x = 1
    · let y := Units.mk0 x (show x ≠ 0 by intro e; rw [e, map_zero] at hx; exact zero_ne_one hx)
      have h1 := unitary_test_unit χ hv (u * y) (hm.trans hx)
      have h2 := unitary_test_unit χ hv y hx
      rw [map_mul, map_mul, he u hd, one_mul] at h1
      exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit _).map χ)) (h1.trans h2.symm)
    · rw [unitaryLocalTest, unitaryLocalTest, if_pos hv, if_pos hv, dif_neg hx, dif_neg (hm.trans_ne hx)]
  · rw [unitary_test_away χ hv, unitary_test_away χ hv]
    apply if_congr _ rfl rfl
    change Valued.v (u.val * x) ≤ 1 ↔ Valued.v x ≤ 1
    rw [hm]

theorem unitary_test_support (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (x : FiniteAdeleRing (𝓞 K) K) :
    (Function.mulSupport (fun v => unitaryLocalTest q χ v (x v))).Finite := by
  have hi : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) := by
    intro v w h
    exact HeightOneSpectrum.ext h
  have hf := (UniqueFactorizationMonoid.factors q.val).toFinset.finite_toSet.preimage hi.injOn
  change ∀ᶠ v in cofinite, unitaryLocalTest q χ v (x v) = 1
  filter_upwards [hf.compl_mem_cofinite, x.property] with v hv hx
  have hn : ¬ v.asIdeal ∣ q.val := fun hd => hv ((mem_ideal_prime_factors q _).mpr ⟨v.prime, hd⟩)
  rw [unitary_test_away χ hn, if_pos (show x v ∈ v.adicCompletionIntegers K from hx)]

noncomputable def unitaryTest (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (d : UnitaryArchData K) (x : AdeleRing (𝓞 K) K) : ℂ :=
  unitaryGaussian d x.1 * ∏ᶠ v, unitaryLocalTest q χ v (x.2 v)

theorem unitary_test_outside (χ : NarrowIdele K →* ℂ) (v : HeightOneSpectrum (𝓞 K))
    {x : v.adicCompletion K} (hx : x ∉ v.adicCompletionIntegers K) :
    unitaryLocalTest q χ v x = 0 := by
  have h : Valued.v x ≠ 1 := fun e => hx e.le
  unfold unitaryLocalTest
  split
  · rfl
  · rfl

theorem unitary_test_one (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (d : UnitaryArchData K) : unitaryTest q χ d 1 ≠ 0 := by
  have h (v : HeightOneSpectrum (𝓞 K)) : unitaryLocalTest q χ v 1 = 1 := by
    by_cases hv : v.asIdeal ∣ q.val
    · simpa only [Units.val_one, map_one, mul_one] using
        unitary_test_unit χ hv (1 : (v.adicCompletion K)ˣ) (map_one _)
    · rw [unitary_test_away χ hv, if_pos (one_mem _)]
  have he : (∏ᶠ v : HeightOneSpectrum (𝓞 K), unitaryLocalTest q χ v 1) = 1 :=
    finprod_eq_one_of_forall_eq_one h
  change unitaryGaussian d 1 * (∏ᶠ v : HeightOneSpectrum (𝓞 K), unitaryLocalTest q χ v 1) ≠ 0
  rw [he, mul_one]
  exact unitaryGaussian_one_ne d

theorem unitary_local_prime {χ : NarrowIdele K →* ℂ} (hu : NarrowUnramified q χ)
    (P : PrimeAway q) (x : ((narrowPlace P).adicCompletion K)ˣ)
    (hx : Valued.v x.val = Multiplicative.ofAdd (-1 : ℤ)) :
    narrowIdealWeight χ (primeToIdealOfPrime P) = χ (unitaryLocal (narrowPlace P) x) := by
  apply unitary_weight_prime hu
  exact ⟨rfl, by rw [unitaryLocal_same, hx], fun _ hw => unitaryLocal_ne _ _ hw⟩


theorem unitary_test_locally_constant (q : (Ideal (𝓞 K))⁰) {χ : NarrowIdele K →* ℂ}
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) (v : HeightOneSpectrum (𝓞 K)) :
    IsLocallyConstant (unitaryLocalTest q χ v) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  rcases lt_trichotomy (Valued.v x) 1 with hx | hx | hx
  · have h (y : v.adicCompletion K) (hy : Valued.v y < 1) :
        unitaryLocalTest q χ v y = if v.asIdeal ∣ q.val then 0 else 1 := by
      have hi : y ∈ v.adicCompletionIntegers K := hy.le
      simp [unitaryLocalTest, hy.ne, hi]
    filter_upwards [(Valued.isOpen_ball (R := v.adicCompletion K) 1).mem_nhds hx] with y hy
    exact (h y hy).trans (h x hx).symm
  · have hne : x ≠ 0 := by intro e; rw [e, map_zero] at hx; exact zero_ne_one hx
    obtain ⟨n, _, h⟩ := unitary_test_conductor (q := q) hc hn v
    have ht : Continuous (fun y : v.adicCompletion K => y / x - 1) :=
      (continuous_id.div_const _).sub continuous_const
    have ho := Valued.isOpen_closedball (R := v.adicCompletion K)
      (WithZero.coe_ne_zero (a := Multiplicative.ofAdd (-(n : ℤ))))
    have hb : Valued.v (x / x - 1) ≤ Multiplicative.ofAdd (-(n : ℤ)) := by
      rw [div_self hne, sub_self, map_zero]; exact bot_le
    filter_upwards [(ho.preimage ht).mem_nhds hb,
      (Valued.isOpen_sphere (v.adicCompletion K) one_ne_zero).mem_nhds hx] with y hy he
    have hu : Valued.v (y / x) = 1 := by
      rw [map_div₀, show Valued.v y = 1 from he, hx, div_one]
    let u := Units.mk0 (y / x) (show y / x ≠ 0 by intro e; rw [e, map_zero] at hu; exact zero_ne_one hu)
    have H := h u hu hy x
    change unitaryLocalTest q χ v (y / x * x) = _ at H
    rwa [div_mul_cancel₀ _ hne] at H
  · filter_upwards [(Valued.isOpen_sphere (v.adicCompletion K)
      (zero_lt_one.trans hx).ne').mem_nhds (x := x) rfl] with y hy
    have h : 1 < Valued.v y := hx.trans_eq (show Valued.v y = Valued.v x from hy).symm
    exact (unitary_test_outside χ v (not_le.mpr h)).trans
      (unitary_test_outside χ v (not_le.mpr hx)).symm

/-- The only local compactness input needed here is compactness of the
ring of integers of the nonarchimedean local field. -/
theorem unitary_test_compact (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    HasCompactSupport (unitaryLocalTest q χ v) :=
  HasCompactSupport.intro' hv hv.isClosed fun _ hx => unitary_test_outside χ v hx

end Manin
