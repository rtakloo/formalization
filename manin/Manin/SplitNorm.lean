import Manin.PrimeFibers
import Manin.RelativePrimes

/-! §6. Select a finite place of norm p above a completely split
rational prime. Complete splitting is expressed by the count of primes
above p, with no Galois hypothesis. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {p : ℕ} {K : Type*} [Field K] [NumberField K]

theorem rational_span_maximal (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal := by
  have hn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact ((Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hn)

theorem absNorm_of_inertiaDeg_one (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hf : (Ideal.span {(p : ℤ)}).inertiaDeg P = 1) : Ideal.absNorm P = p := by
  let I := Ideal.span {(p : ℤ)}
  haveI : I.IsMaximal := rational_span_maximal hp
  haveI : P.LiesOver I := hP.2
  have hi : Ideal.absNorm I = p := by
    have hn : Algebra.norm ℤ (p : ℤ) = (p : ℤ) := by
      simpa using (Algebra.norm_algebraMap_of_basis (Basis.singleton Unit ℤ) (p : ℤ))
    unfold I
    rw [Ideal.absNorm_span_singleton, hn, Int.natAbs_natCast]
  have he : Ideal.absNorm P = Ideal.absNorm I ^ I.inertiaDeg P := by
    letI := Ideal.Quotient.field I
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Ideal.inertiaDeg_algebraMap]
    exact Module.natCard_eq_pow_finrank
  change I.inertiaDeg P = 1 at hf
  rw [he, hi, hf, pow_one]

theorem inertiaDeg_one_of_split (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K)
    {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    (Ideal.span {(p : ℤ)}).inertiaDeg P = 1 := by
  classical
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  haveI : I.IsMaximal := rational_span_maximal hp
  change (I.primesOver (𝓞 K)).ncard = _ at hs
  change P ∈ I.primesOver (𝓞 K) at hP
  rw [← coe_primesOverFinset hI (𝓞 K), Set.ncard_coe_Finset] at hs
  rw [← coe_primesOverFinset hI (𝓞 K), Finset.mem_coe] at hP
  let F := fun Q : Ideal (𝓞 K) =>
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) I Q * I.inertiaDeg Q
  have hl : ∀ Q ∈ primesOverFinset I (𝓞 K), 1 ≤ F Q := by
    intro Q hQ
    have hmem : Q ∈ I.primesOver (𝓞 K) := by
      rw [← coe_primesOverFinset hI (𝓞 K)]
      exact hQ
    haveI : Q.LiesOver I := hmem.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero
      (Ideal.Factors.ramificationIdx_ne_zero (S := 𝓞 K) I ⟨Q,hQ⟩)) (Ideal.inertiaDeg_pos I Q)
  have he : (∑ _ ∈ primesOverFinset I (𝓞 K), (1 : ℕ)) =
      ∑ Q ∈ primesOverFinset I (𝓞 K), F Q := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hs]
    exact (Ideal.sum_ramification_inertia (𝓞 K) I ℚ K hI).symm
  have hone : F P = 1 := ((Finset.sum_eq_sum_iff_of_le hl).mp he P hP).symm
  exact Nat.eq_one_of_mul_eq_one_left hone

theorem exists_place_absNorm_of_inertiaDeg_one (K : Type*) [Field K] [NumberField K]
    (hp : p.Prime)
    (hf : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (Ideal.span {(p : ℤ)}).inertiaDeg P = 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal = p := by
  haveI := rational_span_maximal hp
  obtain ⟨P, hP, hl⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral
    (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hm : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hP.isPrime, hl⟩
  have hn := absNorm_of_inertiaDeg_one hp hm (hf P hm)
  exact ⟨⟨P, hP.isPrime, mt Ideal.absNorm_eq_zero_iff.mpr (hn.trans_ne hp.ne_zero)⟩, hn⟩

theorem exists_place_absNorm_of_split (K : Type*) [Field K] [NumberField K]
    (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal = p :=
  exists_place_absNorm_of_inertiaDeg_one K hp fun _ hP => inertiaDeg_one_of_split hp hs hP

theorem exists_place_absNorm_of_split_extension (K : Type*) [Field K] [NumberField K]
    {E : Type*} [Field E] [NumberField E] [Algebra K E] (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal = p := by
  obtain ⟨w, hw⟩ := exists_place_absNorm_of_split E hp hs
  have hn : w.asIdeal.under (𝓞 K) ≠ ⊥ := by
    have hmem : (p : 𝓞 K) ∈ w.asIdeal.under (𝓞 K) := by
      rw [Ideal.mem_comap, map_natCast, ← hw]
      exact Ideal.absNorm_mem _
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hmem
  let v : HeightOneSpectrum (𝓞 K) := ⟨w.asIdeal.under (𝓞 K), inferInstance, hn⟩
  have hm : w.asIdeal ∈ v.asIdeal.primesOver (𝓞 E) := ⟨w.isPrime, ⟨rfl⟩⟩
  have hd : Ideal.absNorm v.asIdeal ∣ p := by
    rw [← hw, relativePrime_absNorm hm]
    exact dvd_pow_self _ (relativePrime_inertiaDeg_pos hm).ne'
  exact ⟨v, (hp.eq_one_or_self_of_dvd _ hd).resolve_left
    (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)⟩

end Manin
