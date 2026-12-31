import Manin.NarrowRelation
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! Lemma 3.3. Fractional principal ratios for the narrow ray congruence. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- The difference x − 1 belongs to q after clearing a denominator
invertible modulo q. The real components of x must all be positive. -/
def NarrowPrincipal (q : (Ideal (𝓞 K))⁰) (x : Kˣ) : Prop :=
  (∀ σ : K →+* ℝ, 0 < σ x) ∧
  ∃ b : 𝓞 K, b ≠ 0 ∧ IsUnit (Ideal.Quotient.mk q.val b) ∧
    ∃ r ∈ q.val, ((x : K) - 1) * b = (r : K)

private theorem principalRatio_iff {I J : PrimeToIdeal q} {a b : 𝓞 K} (hb : b ≠ 0) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((a : K) / b) * J.val =
      (I.val : FractionalIdeal (𝓞 K)⁰ K) ↔
    I.val * Ideal.span {b} = J.val * Ideal.span {a} := by
  have h := FractionalIdeal.mk'_mul_coeIdeal_eq_coeIdeal K (I := J.val) (J := I.val)
    (x := a) (mem_nonZeroDivisors_of_ne_zero hb)
  rw [IsFractionRing.mk'_mk_eq_div, mul_comm _ J.val, mul_comm _ I.val] at h
  exact h.trans eq_comm

/-- The quotient identifies precisely the ideals whose ratio is generated
by a totally positive element congruent to one at the modulus. -/
theorem narrowClass_eq_iff_fraction {I J : PrimeToIdeal q} :
    narrowClass I = narrowClass J ↔ ∃ x : Kˣ, NarrowPrincipal q x ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * J.val =
        (I.val : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [narrowClass_eq_iff]
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hu, hv, hs, hi⟩ := narrowRel_iff_normalized.mp h
    have hb' : (b : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb
    let x : Kˣ := Units.mk0 ((a : K) / b)
      (div_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha) hb')
    refine ⟨x, ⟨?_, b, hb, by rw [hv]; exact isUnit_one, a - b, ?_, ?_⟩,
      (principalRatio_iff hb).mpr hi⟩
    · intro σ
      change 0 < σ ((a : K) / b)
      rw [map_div₀]
      exact div_pos (hs σ).1 (hs σ).2
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hu, hv, sub_self]
    · change ((a : K) / b - 1) * b = algebraMap (𝓞 K) K (a - b)
      rw [sub_mul, div_mul_cancel₀ _ hb', one_mul, map_sub]
  · rintro ⟨x, ⟨hs, b, hb, hv, r, hr, hx⟩, hi⟩
    have hb' : (b : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb
    have ha : (↑(r + b) : K) = (x : K) * b := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add]
      rw [sub_mul, one_mul] at hx
      exact (sub_eq_iff_eq_add.mp hx).symm
    have hrb : Ideal.Quotient.mk q.val (r + b) = Ideal.Quotient.mk q.val b := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_add]
    refine ⟨r + b, b, ?_, hb, hrb.symm ▸ hv, hrb, ?_, ?_⟩
    · apply NumberField.RingOfIntegers.coe_ne_zero_iff.mp
      exact ha.trans_ne (mul_ne_zero x.ne_zero hb')
    · intro σ
      rw [ha, map_mul, mul_pos_iff_of_pos_left (hs σ)]
    · apply (principalRatio_iff hb).mp
      rw [ha, mul_div_cancel_right₀ _ hb']
      exact hi

open IsDedekindDomain UniqueFactorizationMonoid

/-- Every positive exponent up to the exact conductor power is tested.
The multiplicative valuation of an element of order n is ofAdd (−n). -/
def NarrowLocal (q : (Ideal (𝓞 K))⁰) (x : Kˣ) : Prop :=
  (∀ σ : K →+* ℝ, 0 < σ x) ∧
    ∀ (v : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → v.asIdeal ^ n ∣ q.val →
      v.valuation K ((x : K) - 1) ≤ Multiplicative.ofAdd (-(n : ℤ))

private theorem unit_valuation {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ q.val)
    {b : 𝓞 K} (hb : IsUnit (Ideal.Quotient.mk q.val b)) : v.valuation K (b : K) = 1 := by
  refine le_antisymm (v.valuation_le_one b) (le_of_not_gt ?_)
  intro h
  have hmem := Ideal.dvd_span_singleton.mp ((v.valuation_lt_one_iff_dvd (K := K) b).mp h)
  have hu := hb.map (Ideal.Quotient.factor (Ideal.dvd_iff_le.mp hv))
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at hu
  exact hu.ne_zero rfl

theorem narrowPrincipal_local {x : Kˣ} (h : NarrowPrincipal q x) : NarrowLocal q x := by
  obtain ⟨hs, b, _, hb, r, hr, he⟩ := h
  refine ⟨hs, fun v n hn hd => ?_⟩
  have hv := unit_valuation (v := v) ((dvd_pow_self _ hn.ne').trans hd) hb
  have hmem := Ideal.dvd_iff_le.mp hd hr
  have ht := (v.intValuation_le_pow_iff_dvd r n).mpr (Ideal.dvd_span_singleton.mpr hmem)
  rw [← v.valuation_eq_intValuationDef (K := K)] at ht
  have hval := congrArg (v.valuation K) he
  rw [map_mul, hv, mul_one] at hval
  exact hval.le.trans ht

private theorem mem_modulus_of_powers {r : 𝓞 K}
    (h : ∀ (v : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → v.asIdeal ^ n ∣ q.val →
      r ∈ v.asIdeal ^ n) : r ∈ q.val := by
  classical
  by_cases hr : r = 0
  · exact hr.symm ▸ q.val.zero_mem
  have hs : Ideal.span {r} ≠ (0 : Ideal (𝓞 K)) := mt Ideal.span_singleton_eq_bot.mp hr
  have hq := nonZeroDivisors.ne_zero q.property
  rw [← Ideal.dvd_span_singleton, dvd_iff_normalizedFactors_le_normalizedFactors hq hs,
    Multiset.le_iff_count]
  intro P
  by_cases hp : P ∈ normalizedFactors q.val
  · have hP := prime_of_normalized_factor _ hp
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    let n := (normalizedFactors q.val).count P
    have hd : P ^ n ∣ q.val := by
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP.ne_zero) hq,
        normalizedFactors_of_irreducible_pow hP.irreducible,
        normalize_eq, ← Multiset.le_count_iff_replicate_le]
    have hm : P ^ n ∣ Ideal.span {r} :=
      Ideal.dvd_span_singleton.mpr (h v n (Multiset.count_pos.mpr hp) hd)
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP.ne_zero) hs,
      normalizedFactors_of_irreducible_pow hP.irreducible,
      normalize_eq, ← Multiset.le_count_iff_replicate_le] at hm
    exact hm
  · rw [Multiset.count_eq_zero.mpr hp]
    exact Nat.zero_le _

omit [NumberField K] in
private theorem narrow_denominator (J : PrimeToIdeal q) :
    ∃ b ∈ J.val, b ≠ 0 ∧ IsUnit (Ideal.Quotient.mk q.val b) := by
  obtain ⟨b, hb, c, hc, he⟩ := J.property.2.exists
  have hone : Ideal.Quotient.mk q.val b = 1 := by
    simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, add_zero, map_one]
      using congrArg (Ideal.Quotient.mk q.val) he
  by_cases h : b = 0
  · rw [h, map_zero] at hone
    obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot J.property.1
    refine ⟨d, hd, hd0, ?_⟩
    have hd1 : Ideal.Quotient.mk q.val d = 1 := by
      rw [← mul_one (Ideal.Quotient.mk q.val d), ← hone, mul_zero]
    rw [hd1]
    exact isUnit_one
  exact ⟨b, hb, h, by rw [hone]; exact isUnit_one⟩

/-- Local conditions suffice for a ratio of integral ideals prime to q.
A denominator in J makes x b integral in I, and the prime powers then
detect membership of (x − 1) b in the full ideal q. -/
theorem narrowLocal_principal {x : Kˣ} (h : NarrowLocal q x) {I J : PrimeToIdeal q}
    (hi : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * J.val =
      (I.val : FractionalIdeal (𝓞 K)⁰ K)) : NarrowPrincipal q x := by
  obtain ⟨b, hb, hb0, hu⟩ := narrow_denominator J
  have hxb : (x : K) * b ∈ (I.val : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hi]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mem_coeIdeal_of_mem _ hb)
  obtain ⟨a, _, ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hxb
  have he : ((x : K) - 1) * b = (↑(a - b) : K) := by
    rw [sub_mul, one_mul, NumberField.RingOfIntegers.coe_eq_algebraMap (a - b), map_sub, ha]
  refine ⟨h.1, b, hb0, hu, a - b, mem_modulus_of_powers (q := q) ?_, he⟩
  intro v n hn hd
  have hv := unit_valuation (v := v) ((dvd_pow_self _ hn.ne').trans hd) hu
  rw [← Ideal.dvd_span_singleton, ← v.intValuation_le_pow_iff_dvd,
    ← v.valuation_eq_intValuationDef (K := K)]
  have hval := congrArg (v.valuation K) he
  rw [map_mul, hv, mul_one] at hval
  exact hval.ge.trans (h.2 v n hn hd)

theorem narrowClass_eq_iff_local {I J : PrimeToIdeal q} :
    narrowClass I = narrowClass J ↔ ∃ x : Kˣ, NarrowLocal q x ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * J.val =
        (I.val : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [narrowClass_eq_iff_fraction]
  constructor
  · rintro ⟨x, hx, hi⟩
    exact ⟨x, narrowPrincipal_local hx, hi⟩
  · rintro ⟨x, hx, hi⟩
    exact ⟨x, narrowLocal_principal hx hi, hi⟩

end Manin
