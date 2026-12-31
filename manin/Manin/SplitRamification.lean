import Manin.SplitNorm

/-! §6. Complete splitting forces ramification index and inertia degree
one, and descends through an arbitrary intermediate number field. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {p : ℕ} {K M : Type*} [Field K] [NumberField K]

theorem ramificationIdx_one_of_split (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K)
    {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) P = 1 := by
  classical
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  haveI : I.IsMaximal := rational_span_maximal hp
  have hmem (Q : Ideal (𝓞 K)) (hQ : Q ∈ primesOverFinset I (𝓞 K)) :
      Q ∈ I.primesOver (𝓞 K) := by
    rw [← coe_primesOverFinset hI (𝓞 K)]
    exact hQ
  let e := Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) I
  have he : ∀ Q ∈ primesOverFinset I (𝓞 K), 1 ≤ e Q := fun Q hQ =>
    Nat.pos_of_ne_zero (Ideal.Factors.ramificationIdx_ne_zero (S := 𝓞 K) I ⟨Q,hQ⟩)
  have heq : (∑ _ ∈ primesOverFinset I (𝓞 K), (1 : ℕ)) =
      ∑ Q ∈ primesOverFinset I (𝓞 K), e Q := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_Finset,
      coe_primesOverFinset hI, show (I.primesOver (𝓞 K)).ncard = _ from hs,
      ← Ideal.sum_ramification_inertia (𝓞 K) I ℚ K hI]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [show I.inertiaDeg Q = 1 from inertiaDeg_one_of_split hp hs (hmem Q hQ), mul_one]
  have hP' : P ∈ primesOverFinset I (𝓞 K) := by
    rw [← Finset.mem_coe, coe_primesOverFinset hI]
    exact hP
  exact ((Finset.sum_eq_sum_iff_of_le he).mp heq P hP').symm

theorem primesOver_of_absNorm (hp : p.Prime) {v : HeightOneSpectrum (𝓞 K)}
    (hv : Ideal.absNorm v.asIdeal = p) :
    v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  have hbelow : rationalPrimeBelow v = p :=
    (hp.eq_one_or_self_of_dvd _ (hv ▸ rationalPrimeBelow_dvd_absNorm v)).resolve_left
      (rationalPrimeBelow_prime v).ne_one
  refine ⟨v.isPrime, ⟨?_⟩⟩
  simpa only [hbelow] using span_rationalPrimeBelow v

variable [Field M] [NumberField M] [Algebra K M]

theorem ramification_and_inertia_of_split_extension (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = Module.finrank ℚ M)
    {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) P = 1 ∧
      (Ideal.span {(p : ℤ)}).inertiaDeg P = 1 := by
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  haveI : I.IsMaximal := rational_span_maximal hp
  haveI : P.LiesOver I := hP.2
  have hne := Ideal.ne_bot_of_liesOver_of_ne_bot hI P
  haveI : P.IsMaximal := hP.1.isMaximal hne
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral P (𝓞 M)
  have hm : Q ∈ I.primesOver (𝓞 M) := ⟨hQ.isPrime, Ideal.LiesOver.trans Q P I⟩
  have he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 M)) I Q = 1 :=
    ramificationIdx_one_of_split hp hs hm
  have hf : I.inertiaDeg Q = 1 := inertiaDeg_one_of_split hp hs hm
  rw [Ideal.ramificationIdx_algebra_tower (Ideal.map_ne_bot_of_ne_bot hne)
    (Ideal.map_ne_bot_of_ne_bot hI) (Ideal.map_le_of_le_comap hQP.over.le)] at he
  rw [Ideal.inertiaDeg_algebra_tower I P Q] at hf
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_right hf⟩

theorem ramificationIdx_one_of_split_extension (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = Module.finrank ℚ M)
    {v : HeightOneSpectrum (𝓞 K)} (hv : Ideal.absNorm v.asIdeal = p) :
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1 :=
  (ramification_and_inertia_of_split_extension hp hs (primesOver_of_absNorm hp hv)).1

theorem split_descends (K : Type*) [Field K] [NumberField K] [Algebra K M]
    (hp : p.Prime)
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = Module.finrank ℚ M) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K := by
  classical
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  haveI : I.IsMaximal := rational_span_maximal hp
  change (I.primesOver (𝓞 K)).ncard = _
  rw [← coe_primesOverFinset hI (𝓞 K), Set.ncard_coe_Finset,
    ← Ideal.sum_ramification_inertia (𝓞 K) I ℚ K hI]
  calc
    _ = ∑ _ ∈ primesOverFinset I (𝓞 K), (1 : ℕ) := by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hm : P ∈ I.primesOver (𝓞 K) := by
        rw [← coe_primesOverFinset hI (𝓞 K)]
        exact hP
      obtain ⟨he,hf⟩ := ramification_and_inertia_of_split_extension hp hs hm
      exact (mul_one (1 : ℕ)).symm.trans (congrArg₂ (· * ·) he.symm hf.symm)

end Manin
