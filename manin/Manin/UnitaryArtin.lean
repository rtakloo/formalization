import Manin.UnitaryRayTower
import Manin.NarrowFraction
import Manin.IdealFactors

namespace Manin
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

variable {K E R L : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field R] [NumberField R] [Field L] [NumberField L]

/-- The full narrow ray class field over E, with every real place in
the modulus. The Artin map is restricted to integral ideals. -/
def UnitaryArtin (q : (Ideal (𝓞 E))⁰) (R : Type) [Field R] [NumberField R] [Algebra E R] : Prop :=
  IsGalois E R ∧ (∀ σ τ : R ≃ₐ[E] R, σ * τ = τ * σ) ∧
  ∃ A : PrimeToIdeal q → (R ≃ₐ[E] R),
    (∀ I J, A (narrowMul I J) = A I * A J) ∧
    (∀ I, A I = 1 ↔ ∃ x : Eˣ, NarrowLocal q x ∧
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) = (I.val : FractionalIdeal (𝓞 E)⁰ E)) ∧
    ∀ I : PrimeToIdeal q, Prime I.val → ∀ Q ∈ I.val.primesOver (𝓞 R),
      Ideal.ramificationIdx (algebraMap (𝓞 E) (𝓞 R)) I.val Q = 1 ∧
      orderOf (A I) = I.val.inertiaDeg Q

def UnitaryRaySupport (q : (Ideal (𝓞 E))⁰) (S : Finset ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ q.val ↔ rationalPrimeBelow v ∈ S

variable {p : ℕ} {q : (Ideal (𝓞 E))⁰} {S : Finset ℕ}

theorem unitary_artin_class [Algebra E R] (h : UnitaryArtin q R)
    (I : PrimeToIdeal q) (hi : Prime I.val) {Q : Ideal (𝓞 R)}
    (hq : Q ∈ I.val.primesOver (𝓞 R)) (hf : I.val.inertiaDeg Q = 1) :
    narrowClass I = 1 := by
  obtain ⟨_,_,A,_,hk,hfrob⟩ := h
  obtain ⟨x,hx,he⟩ := (hk I).mp (orderOf_eq_one_iff.mp ((hfrob I hi Q hq).2.trans hf))
  let J : PrimeToIdeal q := ⟨1,one_ne_zero,isCoprime_one_left⟩
  change narrowClass I = narrowClass J
  apply narrowClass_eq_iff_local.mpr
  refine ⟨x,hx,?_⟩
  rw [show (J.val : FractionalIdeal (𝓞 E)⁰ E) = 1 from
    FractionalIdeal.coeIdeal_eq_one.mpr rfl, mul_one, he]

theorem unitary_distinguished [Algebra K E] [Algebra E R] [Algebra R L] [IsGalois ℚ L]
    (h : UnitaryArtin q R) (hs : UnitaryRaySupport q S)
    (hp : p ∈ unitarySplit L) (hex : p ∉ S) (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ I : PrimeToIdeal q, I.val ∈ v.asIdeal.primesOver (𝓞 E) ∧
      Prime I.val ∧ Ideal.absNorm I.val = p ∧ narrowClass I = 1 := by
  have hr := unitary_fiber_below (K := R) hp.1 (unitary_split_fiber hp)
  have he := unitary_fiber_below (K := E) hp.1 hr
  let Z := Ideal.span {(p : ℤ)}
  have hn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  haveI : Z.IsMaximal :=
    ((Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp.1)).isMaximal
      (mt Ideal.span_singleton_eq_bot.mp hn)
  obtain ⟨P,hP,hvP⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral v.asIdeal (𝓞 E)
  have hz : P ∈ Z.primesOver (𝓞 E) := ⟨hP.isPrime,Ideal.LiesOver.trans P v.asIdeal Z⟩
  have hnP := unitary_rational_norm hp.1 hz
  rw [he P hz, pow_one] at hnP
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨P,hP.isPrime,mt Ideal.absNorm_eq_zero_iff.mpr (hnP.trans_ne hp.1.ne_zero)⟩
  have hw : rationalPrimeBelow w = p :=
    (Nat.prime_dvd_prime_iff_eq (rationalPrimeBelow_prime w) hp.1).mp
      (hnP ▸ (show rationalPrimeBelow w ∣ Ideal.absNorm P from rationalPrimeBelow_dvd_absNorm w))
  have hw' : ¬ P ∣ q.val := fun hd => hex (hw ▸ (hs w).mp hd)
  let I : PrimeToIdeal q := ⟨P,w.ne_bot,primeAway_coprime (q := q) ⟨P,w.prime,hw'⟩⟩
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral P (𝓞 R)
  haveI : P.LiesOver Z := hz.2
  have hq : Z.inertiaDeg Q = 1 := hr Q ⟨hQ.isPrime,Ideal.LiesOver.trans Q P Z⟩
  rw [Ideal.inertiaDeg_algebra_tower Z P Q] at hq
  exact ⟨I,⟨hP.isPrime,hvP⟩,w.prime,hnP,unitary_artin_class h I w.prime
    (Q := Q) ⟨hQ.isPrime,hPQ⟩ (Nat.eq_one_of_mul_eq_one_left hq)⟩

theorem unitary_marking_primes {ι : Type} (K : Type) [Field K] [NumberField K]
    (E R : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [Algebra K L] [∀ i, Algebra K (E i)] [∀ i, Algebra (E i) (R i)]
    [∀ i, Algebra (R i) L] [IsGalois ℚ L]
    (q : ∀ i, (Ideal (𝓞 (E i)))⁰) (h : ∀ i, UnitaryArtin (q i) (R i))
    (hs : ∀ i, UnitaryRaySupport (q i) S) (hp : p ∈ unitarySplit L) (hex : p ∉ S) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      Ideal.absNorm v.asIdeal = p ∧
      ∃ I : ∀ i, PrimeToIdeal (q i), ∀ i,
        (I i).val ∈ v.asIdeal.primesOver (𝓞 (E i)) ∧ Prime (I i).val ∧
        Ideal.absNorm (I i).val = p ∧ narrowClass (I i) = 1 := by
  obtain ⟨v,hv,hn⟩ := unitary_base_choice hp.1
    (unitary_fiber_below (K := K) hp.1 (unitary_split_fiber hp))
  exact ⟨v,hv,hn,Classical.axiomOfChoice (fun i =>
    unitary_distinguished (h i) (hs i) hp hex v hv)⟩

end Manin
