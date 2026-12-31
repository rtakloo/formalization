import Manin.SplitNorm
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Norms of rational numbers in the degree-one unramified completion. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped NumberField Classical

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
    {v : HeightOneSpectrum (𝓞 K)}

theorem ramification_eq_count (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal =
    (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : 𝓞 K)})).factors := by
  let I := Ideal.span {(p : 𝓞 K)}
  have hn : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hc (n : ℕ) : I ≤ v.asIdeal ^ n ↔ n ≤ (Associates.mk v.asIdeal).count
      (Associates.mk I).factors := by
    rw [← Ideal.dvd_iff_le, ← Associates.mk_dvd_mk]
    simp only [Associates.dvd_eq_le]
    rw [Associates.mk_pow, Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hn)
        v.associates_irreducible]
  have hi : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = I := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  apply Ideal.ramificationIdx_spec
  · rw [hi, hc]
  · rw [hi, hc]
    exact Nat.not_succ_le_self _

theorem norm_prime_unramified (hp : p.Prime) (hv : Ideal.absNorm v.asIdeal = p)
    (he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1) :
    ‖(p : v.adicCompletion K)‖ = (p : ℝ)⁻¹ := by
  have h := v.embedding_mul_absNorm (x := (p : 𝓞 K)) (show (p : 𝓞 K) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [HeightOneSpectrum.maxPowDividing, ← ramification_eq_count hp, he, pow_one, hv] at h
  have hc : FinitePlace.embedding v ((p : 𝓞 K) : K) = (p : v.adicCompletion K) := by
    change algebraMap (𝓞 K) (v.adicCompletion K) (p : 𝓞 K) = _
    rw [map_natCast]
  rw [hc] at h
  exact eq_inv_of_mul_eq_one_left h

theorem norm_nat_cast_of_not_dvd (hp : p.Prime) (hv : Ideal.absNorm v.asIdeal = p)
    {n : ℕ} (h : ¬ p ∣ n) : ‖(n : v.adicCompletion K)‖ = 1 := by
  have he : rationalPrimeBelow v = p :=
    (hp.eq_one_or_self_of_dvd _ (hv ▸ rationalPrimeBelow_dvd_absNorm v)).resolve_left
      (rationalPrimeBelow_prime v).ne_one
  have hn : (n : 𝓞 K) ∉ v.asIdeal := by
    intro ha
    have hmem : (n : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [Ideal.mem_comap, map_natCast]
      exact ha
    rw [← span_rationalPrimeBelow,he,Ideal.mem_span_singleton] at hmem
    exact h (by exact_mod_cast hmem)
  have ha := (FinitePlace.norm_eq_one_iff_not_mem v (n : 𝓞 K)).mpr hn
  change ‖algebraMap (𝓞 K) (v.adicCompletion K) (n : 𝓞 K)‖ = 1 at ha
  rw [map_natCast] at ha
  exact ha

end Manin
