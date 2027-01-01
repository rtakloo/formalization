import Manin.HomLocalProduct

/-! Proposition 13.1, local measures. The trace dual of the ring of integers of a number
field, described at every finite place by the exponent of the different. -/
namespace Manin
open IsDedekindDomain NumberField Multiplicative
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- Powers of a finite place divide the different up to the exponent. -/
theorem hom_local_exponent_le (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    differentIdeal ℤ (𝓞 K) ≤ v.asIdeal ^ n ↔ n ≤ homLocalExponent v := by
  classical
  have h := Associates.prime_pow_dvd_iff_le (k := n)
    (Associates.mk_ne_zero.mpr (hom_local_different_ne_zero K)) v.associates_irreducible
  rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le] at h
  exact h

/-- Elements of the different have valuation at most exp(-e) at each finite place. -/
theorem hom_local_different_le (v : HeightOneSpectrum (𝓞 K)) {d : 𝓞 K}
    (hd : d ∈ differentIdeal ℤ (𝓞 K)) : v.valuation K (d : K) ≤
      ((ofAdd (-(homLocalExponent v : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have h := (hom_local_exponent_le v _).mpr le_rfl hd
  exact (v.valuation_eq_intValuationDef d).trans_le
    ((v.intValuation_le_pow_iff_dvd d _).mpr (Ideal.dvd_span_singleton.mpr h))

/-- At each finite place some element of the different has valuation exactly exp(-e). -/
theorem hom_local_different_exact (v : HeightOneSpectrum (𝓞 K)) :
    ∃ d ∈ differentIdeal ℤ (𝓞 K), v.valuation K (d : K) =
      ((ofAdd (-(homLocalExponent v : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have h : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal ^ (homLocalExponent v + 1) := by
    rw [hom_local_exponent_le]
    omega
  obtain ⟨d, hd, hn⟩ := SetLike.not_le_iff_exists.mp h
  refine ⟨d, hd, le_antisymm (hom_local_different_le v hd) ?_⟩
  have hd0 : d ≠ 0 := fun h0 => hn (h0 ▸ Ideal.zero_mem _)
  have h1 : ¬ v.intValuationDef d ≤
      ((ofAdd (-((homLocalExponent v + 1 : ℕ) : ℤ)) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) := by
    rw [v.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
    exact hn
  have h2 := v.valuation_eq_intValuationDef (K := K) d
  rw [v.intValuationDef_if_neg hd0] at h1 h2
  refine le_of_le_of_eq ?_ h2.symm
  rw [WithZero.coe_le_coe, ofAdd_le] at h1 ⊢
  push_cast at h1
  omega

/-- The trace pairing of x with every global integer is an integer exactly when the
valuation of x is at most exp(e) at every finite place, e the exponent of the different. -/
theorem hom_local_trace_dual_iff (x : K) :
    (∀ b : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (x * (b : K)) = n) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤
        ((ofAdd (homLocalExponent v : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hD : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (hom_local_different_ne_zero K)
  have h1 : (∀ b : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (x * (b : K)) = n) ↔
      x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h0 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := one_ne_zero
    rw [FractionalIdeal.mem_dual h0]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨n, hn⟩ := h b
      exact ⟨n, hn.symm⟩
    · intro h b
      obtain ⟨n, hn⟩ := h (b : K) ((FractionalIdeal.mem_one_iff _).mpr ⟨b, rfl⟩)
      exact ⟨n, hn.symm⟩
  have h2 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K, inv_inv]
  rw [h1, h2, FractionalIdeal.mem_inv_iff hD]
  constructor
  · intro h v
    obtain ⟨d, hd, hv⟩ := hom_local_different_exact v
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp
      (h (d : K) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨d, hd, rfl⟩))
    have h3 : v.valuation K x * v.valuation K (d : K) ≤ 1 := by
      rw [← map_mul, ← hb]
      exact v.valuation_le_one b
    rw [hv, ofAdd_neg, WithZero.coe_inv] at h3
    exact ((mul_inv_le_iff₀ (WithZero.zero_lt_coe _)).mp h3).trans_eq (one_mul _)
  · intro h y hy
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    have h3 : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x * (d : K)) ≤ 1 := by
      intro v
      rw [map_mul]
      refine (mul_le_mul' (h v) (hom_local_different_le v hd)).trans_eq ?_
      rw [← WithZero.coe_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, WithZero.coe_one]
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ h3
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨b, hb⟩

end Manin
