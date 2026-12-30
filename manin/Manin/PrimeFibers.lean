import Manin.PrimeSummability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Int.Basic

/-! §3, Lemma 3.3. The fundamental identity of ramification bounds the
number of places over a rational prime without a Galois hypothesis. -/

namespace Manin

open IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Every summand in the ramification identity is at least one. -/
theorem primesOver_encard_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : Ideal ℤ} [p.IsMaximal] (hp : p ≠ ⊥) :
    (p.primesOver (𝓞 K)).encard ≤ Module.finrank ℚ K := by
  classical
  rw [← coe_primesOverFinset hp (𝓞 K), Set.encard_coe_eq_coe_finsetCard, Nat.cast_le,
      ← Ideal.sum_ramification_inertia (𝓞 K) p ℚ K hp]
  calc
    _ = ∑ _ ∈ primesOverFinset p (𝓞 K), (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro P hP
      have hr := Ideal.Factors.ramificationIdx_ne_zero (S := 𝓞 K) p ⟨P,hP⟩
      have hl : P ∈ p.primesOver (𝓞 K) := by
        rw [← coe_primesOverFinset hp (𝓞 K)]
        exact hP
      haveI : P.LiesOver p := hl.2
      exact Nat.mul_pos (Nat.pos_of_ne_zero hr) (Ideal.inertiaDeg_pos p P)

/-- The positive generator of the contraction to the rational integers. -/
noncomputable def rationalPrimeBelow (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs

omit [NumberField K] in
theorem span_rationalPrimeBelow (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.span ({(rationalPrimeBelow v : ℤ)} : Set ℤ) = v.asIdeal.under ℤ := by
  rw [rationalPrimeBelow, Int.span_natAbs]
  exact Submodule.IsPrincipal.span_singleton_generator _

theorem rationalPrimeBelow_dvd_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    rationalPrimeBelow v ∣ Ideal.absNorm v.asIdeal := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, span_rationalPrimeBelow,
    Ideal.mem_comap, map_natCast]
  exact Ideal.absNorm_mem _

theorem rationalPrimeBelow_prime (v : HeightOneSpectrum (𝓞 K)) :
    (rationalPrimeBelow v).Prime := by
  have hne : (rationalPrimeBelow v : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact ne_zero_of_dvd_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
      (rationalPrimeBelow_dvd_absNorm v)
  rw [Nat.prime_iff_prime_int, ← Ideal.span_singleton_prime hne, span_rationalPrimeBelow]
  infer_instance

theorem rationalPrimeBelow_le_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (rationalPrimeBelow v : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)) (rationalPrimeBelow_dvd_absNorm v))

/-- An injective listing may omit any collection of exceptional primes. -/
theorem primeFiber_encard_le_finrank {ι : Type*} {V : ι → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V) (n : ℕ) :
    {i | rationalPrimeBelow (V i) = n}.encard ≤ Module.finrank ℚ K := by
  by_cases hn : n.Prime
  · let p : Ideal ℤ := Ideal.span {(n : ℤ)}
    have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn.ne_zero)
    haveI : p.IsMaximal := ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hn.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hn)).isMaximal hp
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun i => (V i).asIdeal) ?_ ?_)
      (primesOver_encard_le_finrank K hp)
    · intro i hi
      refine ⟨(V i).isPrime, ⟨?_⟩⟩
      change rationalPrimeBelow (V i) = n at hi
      simpa only [hi] using span_rationalPrimeBelow (V i)
    · exact fun _ _ _ _ he => hV (HeightOneSpectrum.ext he)
  · have he : {i | rationalPrimeBelow (V i) = n} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      change rationalPrimeBelow (V i) = n at hi
      exact hn (hi ▸ rationalPrimeBelow_prime (V i))
    rw [he, Set.encard_empty]
    exact bot_le

variable {V : ℕ → HeightOneSpectrum (𝓞 K)} (hV : Function.Injective V)

include hV

theorem summable_prime_absNorm_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun i => (Ideal.absNorm (V i).asIdeal : ℝ) ^ (-(1 + ε))) :=
  summable_residue_rpow (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε

theorem summable_prime_local_errors {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ}
    (hδ : δ =O[atTop] (fun i => (Ideal.absNorm (V i).asIdeal : ℝ) ^ (-(1 + ε)))) :
    Summable (fun i => δ i + (Ideal.absNorm (V i).asIdeal : ℝ)⁻¹ ^ 2) :=
  summable_local_errors (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε hδ

theorem summable_prime_reference_errors {ε : ℝ} (hε : 0 < ε) {a : ℕ → ℝ}
    (ha : (fun i => a i - 1) =O[atTop]
      (fun i => (Ideal.absNorm (V i).asIdeal : ℝ) ^ (-(1 + ε)))) :
    Summable (fun i => ‖a i - 1‖) :=
  summable_reference_errors (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε ha

end Manin
