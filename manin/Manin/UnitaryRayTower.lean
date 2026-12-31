import Manin.UnitarySplitClass
import Manin.PrimeFibers
import Manin.RelativePrimes

namespace Manin
open IsDedekindDomain NumberField

variable {p : ℕ} {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

private theorem rational_max (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal := by
  have hn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact ((Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hn)

def UnitaryDegreeOneFiber (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (Ideal.span {(p : ℤ)}).inertiaDeg P = 1

theorem unitary_split_fiber [IsGalois ℚ E] (hs : p ∈ unitarySplit E) :
    UnitaryDegreeOneFiber E p := by
  obtain ⟨hp,hd⟩ := hs
  haveI := rational_max hp
  have hn := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0)
  have hi := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn hn (𝓞 E) ℚ E
  rw [hd] at hi
  intro P hP
  haveI := hP.1
  haveI := hP.2
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg _ P ℚ E]
  exact Nat.eq_one_of_mul_eq_one_left
    (Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hi.trans (mul_one _).symm))

theorem unitary_fiber_below [Algebra K E] (hp : p.Prime) (h : UnitaryDegreeOneFiber E p) :
    UnitaryDegreeOneFiber K p := by
  intro P hP
  let I := Ideal.span {(p : ℤ)}
  haveI : I.IsMaximal := rational_max hp
  haveI : P.IsPrime := hP.1
  haveI : P.LiesOver I := hP.2
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P I
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral P (𝓞 E)
  have hq : I.inertiaDeg Q = 1 := h Q ⟨hQ.isPrime,Ideal.LiesOver.trans Q P I⟩
  rw [Ideal.inertiaDeg_algebra_tower I P Q] at hq
  exact Nat.eq_one_of_mul_eq_one_right hq

theorem unitary_rational_norm (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Ideal.absNorm P = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg P := by
  let I := Ideal.span {(p : ℤ)}
  haveI : I.IsMaximal := rational_max hp
  haveI : P.LiesOver I := hP.2
  have hi : Ideal.absNorm I = p := by
    have hn : Algebra.norm ℤ (p : ℤ) = (p : ℤ) := by
      simpa using (Algebra.norm_algebraMap_of_basis (Basis.singleton Unit ℤ) (p : ℤ))
    unfold I
    rw [Ideal.absNorm_span_singleton, hn, Int.natAbs_natCast]
  suffices Ideal.absNorm P = Ideal.absNorm I ^ I.inertiaDeg P by rw [hi] at this; exact this
  letI := Ideal.Quotient.field I
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Ideal.inertiaDeg_algebraMap]
  exact Module.natCard_eq_pow_finrank

theorem unitary_base_choice (hp : p.Prime) (h : UnitaryDegreeOneFiber K p) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      Ideal.absNorm v.asIdeal = p := by
  haveI := rational_max hp
  obtain ⟨P,hP,hl⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral
    (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hm : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hP.isPrime,hl⟩
  have hn := unitary_rational_norm hp hm
  rw [h P hm,pow_one] at hn
  exact ⟨⟨P,hP.isPrime,mt Ideal.absNorm_eq_zero_iff.mpr (hn.trans_ne hp.ne_zero)⟩,hl,hn⟩

end Manin
