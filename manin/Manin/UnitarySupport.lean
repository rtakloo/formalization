import Manin.UnitaryTate

/-! Reindexing when more primes are omitted. Only prime support matters. -/

namespace Manin
open NumberField UniqueFactorizationMonoid
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q Q : (Ideal (𝓞 K))⁰}

def UnitaryNested (q Q : (Ideal (𝓞 K))⁰) : Prop :=
  ∀ P : Ideal (𝓞 K), Prime P → P ∣ q.val → P ∣ Q.val

noncomputable def unitaryExtra (q Q : (Ideal (𝓞 K))⁰) : Finset (PrimeAway q) :=
  (factors Q.val).toFinset.subtype (fun P => Prime P ∧ ¬ P ∣ q.val)

theorem unitaryExtra_mem (P : PrimeAway q) :
    P ∈ unitaryExtra q Q ↔ P.val ∣ Q.val := by
  rw [unitaryExtra, Finset.mem_subtype, mem_ideal_prime_factors, and_iff_right P.property.1]

private theorem coprime_if {I J : Ideal (𝓞 K)} (hi : I ≠ ⊥)
    (h : ∀ P : Ideal (𝓞 K), Prime P → P ∣ J → ¬ P ∣ I) : IsCoprime I J := by
  have hr : IsRelPrime I J :=
    (isRelPrime_iff_no_prime_factors hi).mpr fun _ ha hb hp => h _ hp hb ha
  exact Ideal.isCoprime_iff_gcd.mpr (isUnit_iff_eq_one.mp
    (hr (gcd_dvd_left _ _) (gcd_dvd_right _ _)))

noncomputable def unitaryRestrict (h : UnitaryNested q Q) (I : PrimeToIdeal Q) :
    PrimeToIdeal q :=
  ⟨I.val, I.property.1, coprime_if I.property.1 fun P hp hd hi =>
    hp.not_unit (I.property.2.isUnit_of_dvd' hi (h P hp hd))⟩

private theorem restrict_avoid (J : PrimeToIdeal Q) (P : PrimeAway q)
    (hp : P ∈ unitaryExtra q Q) : ¬ P.val ∣ J.val := by
  have hd : P.val ∣ Q.val := (unitaryExtra_mem P).mp hp
  exact fun h => P.property.1.not_unit (J.property.2.isUnit_of_dvd' h hd)

private theorem restrict_coprime (I : PrimeToIdeal q)
    (he : ∀ P ∈ unitaryExtra q Q, ¬ P.val ∣ I.val) : IsCoprime I.val Q.val := by
  apply coprime_if I.property.1
  intro P hp hd hI
  have hn : ¬ P ∣ q.val := fun hq => hp.not_unit (I.property.2.isUnit_of_dvd' hI hq)
  let R : PrimeAway q := ⟨P, hp, hn⟩
  have hR : R ∈ unitaryExtra q Q := (unitaryExtra_mem R).mpr hd
  exact he R hR hI

theorem unitaryRestrict_val (h : UnitaryNested q Q) (I : PrimeToIdeal Q) :
    (unitaryRestrict h I).val = I.val := by cases I; rfl

private theorem restrict_range (h : UnitaryNested q Q) (I : PrimeToIdeal q) :
    I ∈ Set.range (unitaryRestrict h) ↔ ∀ P ∈ unitaryExtra q Q, ¬ P.val ∣ I.val := by
  constructor
  · rintro ⟨J, hJ⟩ P hp
    rw [← hJ, unitaryRestrict_val]
    exact restrict_avoid J P hp
  · intro he
    let J : PrimeToIdeal Q := ⟨I.val, I.property.1, restrict_coprime I he⟩
    refine ⟨J, Subtype.ext ?_⟩
    rw [unitaryRestrict_val]

private theorem restrict_sum_aux {A B : Type} (r : A → B) (hr : Function.Injective r)
    (p : B → Prop) [DecidablePred p] (he : ∀ b, b ∈ Set.range r ↔ p b)
    (f : B → ℂ) {L : ℂ} (hs : HasSum (fun b => if p b then f b else 0) L) :
    HasSum (fun a => f (r a)) L := by
  let g := fun b => if p b then f b else 0
  have hz (b : B) (hb : b ∉ Set.range r) : g b = 0 := if_neg (mt (he b).mpr hb)
  exact ((hr.hasSum_iff hz).mpr hs).congr_fun fun a => (if_pos ((he _).mp ⟨a, rfl⟩)).symm

theorem unitaryRestrict_sum (h : UnitaryNested q Q) (f : PrimeToIdeal q → ℂ) {L : ℂ}
    (hs : HasSum (fun I : PrimeToIdeal q =>
      if ∀ P ∈ unitaryExtra q Q, ¬ P.val ∣ I.val then f I else 0) L) :
    HasSum (fun I : PrimeToIdeal Q => f (unitaryRestrict h I)) L := by
  have hj : Function.Injective (unitaryRestrict h) := by
    intro I J he
    have hval := congrArg (fun L : PrimeToIdeal q => L.val) he
    dsimp only at hval
    rw [unitaryRestrict_val, unitaryRestrict_val] at hval
    exact Subtype.ext hval
  exact restrict_sum_aux _ hj _ (restrict_range h) f hs

omit [NumberField K] in
theorem unitary_one_nested (Q : (Ideal (𝓞 K))⁰) : UnitaryNested 1 Q := by
  intro P hp hd
  exact (hp.not_unit (isUnit_of_dvd_one hd)).elim

theorem unitary_norm_term_mul (s : ℂ) :
    IdealMultiplicative (fun I : PrimeToIdeal q => (idealNorm I : ℂ) ^ (-s)) := by
  constructor
  · intro I hi
    dsimp only
    rw [idealNorm_multiplicative.1 I hi, Complex.ofReal_one, Complex.one_cpow]
  · intro I J L hl
    dsimp only
    rw [idealNorm_multiplicative.2 I J L hl, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (zero_le_one.trans (one_le_idealNorm I))
        (zero_le_one.trans (one_le_idealNorm J))]

end Manin
