import Manin.UnitaryTuple

/-! §19. Rational prime divisors of the product of ideal norms. The
place index retains its label even when several fields coincide. -/

namespace Manin

open IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {p : ℕ} {v : UnitaryPlace K}

theorem unitary_mem_places :
    v ∈ unitaryPlaces K p ↔ rationalPrimeBelow v.2 = p := by
  rw [unitaryPlaces, Finset.mem_sigma, and_iff_right (Finset.mem_univ _), unitary_mem_above]

theorem unitary_places_card (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (p : ℕ) :
    (unitaryPlaces K p).card ≤ ∑ i, Module.finrank ℚ (K i) := by
  rw [unitaryPlaces, Finset.card_sigma]
  exact Finset.sum_le_sum fun i _ => unitary_above_card (K i) p

theorem unitary_place_dvd (hv : v ∈ unitaryPlaces K p) : p ∣ unitaryPlaceNorm v := by
  rw [← unitary_mem_places.mp hv]
  exact rationalPrimeBelow_dvd_absNorm v.2

private theorem norm_above {E : Type} [Field E] [NumberField E] (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 E)) (hw : rationalPrimeBelow w = p) :
    Ideal.absNorm w.asIdeal = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg w.asIdeal := by
  apply unitary_rational_norm hp
  refine ⟨w.isPrime, ⟨?_⟩⟩
  simpa only [hw] using span_rationalPrimeBelow w

theorem unitary_place_norm (hp : p.Prime) (hv : v ∈ unitaryPlaces K p) :
    unitaryPlaceNorm v = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg v.2.asIdeal :=
  norm_above hp v.2 (unitary_mem_places.mp hv)

theorem unitary_place_norm_dvd_cases (hp : p.Prime) (hv : v ∈ unitaryPlaces K p) :
    unitaryPlaceNorm v = p ∨ p ^ 2 ∣ unitaryPlaceNorm v := by
  let f := (Ideal.span {(p : ℤ)}).inertiaDeg v.2.asIdeal
  have hn : unitaryPlaceNorm v = p ^ f := unitary_place_norm hp hv
  have hz : f ≠ 0 := by
    intro he
    have hd := unitary_place_dvd hv
    rw [hn, he, pow_zero] at hd
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  rw [hn]
  by_cases he : f = 1
  · left
    rw [he, pow_one]
  · exact Or.inr (pow_dvd_pow p (by omega))

theorem unitary_place_norm_cases (hp : p.Prime) (hv : v ∈ unitaryPlaces K p) :
    unitaryPlaceNorm v = p ∨ p ^ 2 ≤ unitaryPlaceNorm v := by
  have hn : 0 < unitaryPlaceNorm v :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.2.ne_bot)
  exact (unitary_place_norm_dvd_cases hp hv).imp_right (Nat.le_of_dvd hn)

private theorem dvd_norm_place {E : Type} [Field E] [NumberField E] (hp : p.Prime)
    (A : Ideal (𝓞 E)) (ha : A ≠ 0) (hd : p ∣ Ideal.absNorm A) :
    ∃ w : HeightOneSpectrum (𝓞 E), rationalPrimeBelow w = p ∧ w.asIdeal ∣ A := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hu => exact (hp.not_isUnit (isUnit_of_dvd_unit hd (hu.map Ideal.absNorm))).elim
  | h₃ a b ha' hb ih =>
    rw [map_mul] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · let w : HeightOneSpectrum (𝓞 E) := ⟨b, Ideal.isPrime_of_prime hb, hb.ne_zero⟩
      have hw := rationalPrimeBelow_prime w
      have hn : p ∣ Ideal.absNorm w.asIdeal := h
      rw [norm_above hw w rfl] at hn
      exact ⟨w, ((Nat.prime_dvd_prime_iff_eq hp hw).mp (hp.dvd_of_dvd_pow hn)).symm,
        dvd_mul_right _ _⟩
    · obtain ⟨w, hw, hwa⟩ := ih ha' h
      exact ⟨w, hw, hwa.trans (dvd_mul_left _ _)⟩

variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

theorem unitary_dvd_tuple_iff (J : UnitaryTuple q) (hp : p.Prime) :
    p ∣ unitaryTupleNorm q J ↔ ∃ v ∈ unitaryPlaces K p, unitaryHits q v J := by
  rw [unitaryTupleNorm, hp.prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨i, _, hd⟩
    obtain ⟨w, hw, hwJ⟩ := dvd_norm_place hp (J i).val (J i).property.1 hd
    exact ⟨⟨i, w⟩, unitary_mem_places.mpr hw, hwJ⟩
  · rintro ⟨w, hw, hwJ⟩
    exact ⟨w.1, Finset.mem_univ _, (unitary_place_dvd hw).trans (map_dvd Ideal.absNorm hwJ)⟩

theorem unitary_no_hits {S : Finset ℕ} (hs : ∀ i, UnitaryRaySupport (q i) S) (hp : p ∈ S)
    (hv : v ∈ unitaryPlaces K p) (J : UnitaryTuple q) : ¬ unitaryHits q v J := by
  have hd : v.2.asIdeal ∣ (q v.1).val :=
    (hs v.1 v.2).mpr ((unitary_mem_places.mp hv).symm ▸ hp)
  exact fun h => v.2.prime.not_unit ((J v.1).property.2.isUnit_of_dvd' h hd)

theorem unitary_omitted_not_dvd {S : Finset ℕ} (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (hS : p ∈ S) (J : UnitaryTuple q) : ¬ p ∣ unitaryTupleNorm q J := by
  rw [unitary_dvd_tuple_iff q J hp]
  rintro ⟨w, hw, h⟩
  exact unitary_no_hits q hs hS hw J h

end Manin
