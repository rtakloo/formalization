import Manin.SplitMetric

/-! Restriction of the norm of the unramified degree-one completion to ℚ. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 K)}

theorem norm_nat_split (hv : Ideal.absNorm v.asIdeal = p)
    (he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1)
    (a : ℕ) : ‖(a : v.adicCompletion K)‖ = ‖(a : ℚ_[p])‖ := by
  by_cases h : a = 0
  · simp [h]
  obtain ⟨n,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h p hp.out.ne_one
  have h1 : ‖(b : ℚ_[p])‖ = 1 := by
    have hnd : ¬ (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hb
    have hle := padicNormE.norm_int_le_one (p := p) (b : ℤ)
    have hge := not_lt.mp (mt (padicNormE.norm_int_lt_one_iff_dvd (p := p) b).mp hnd)
    simpa only [Int.cast_natCast] using le_antisymm hle hge
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_mul,
    norm_pow, norm_prime_unramified hp.out hv he, padicNormE.norm_p,
    norm_nat_cast_of_not_dvd hp.out hv hb, h1]

theorem norm_rat_split (hv : Ideal.absNorm v.asIdeal = p)
    (he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1)
    (r : ℚ) : ‖(r : v.adicCompletion K)‖ = ‖(r : ℚ_[p])‖ := by
  have hi (a : ℤ) : ‖(a : v.adicCompletion K)‖ = ‖(a : ℚ_[p])‖ := by
    cases a with
    | ofNat n => simpa using norm_nat_split hv he n
    | negSucc n => simpa only [Int.cast_negSucc, norm_neg] using norm_nat_split hv he (n + 1)
  rw [Rat.cast_def, Rat.cast_def, norm_div, norm_div, hi, norm_nat_split hv he]

end Manin
