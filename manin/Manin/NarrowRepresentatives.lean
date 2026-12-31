import Manin.NarrowFinite
import Manin.NarrowFraction

/-! Lemma 3.3. A fractional ideal prime to the modulus is a quotient
of two integral ideals prime to it. Clearing the two denominators identifies
its narrow class and gives an integral representative. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- The ratio of two class labels detects exactly narrow principal
equivalence between fractional ideals, at the full conductor depth. -/
theorem narrowFraction_eq_iff {I J L M : PrimeToIdeal q} :
    narrowClass I / narrowClass J = narrowClass L / narrowClass M ↔
      ∃ x : Kˣ, NarrowLocal q x ∧
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * ((L.val : FractionalIdeal (𝓞 K)⁰ K) / (M.val : FractionalIdeal (𝓞 K)⁰ K)) =
          (I.val : FractionalIdeal (𝓞 K)⁰ K) / (J.val : FractionalIdeal (𝓞 K)⁰ K) := by
  have hM : (M.val : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr M.property.1
  have hJ : (J.val : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr J.property.1
  rw [div_eq_div_iff_mul_eq_mul,
    ← narrowClass_multiplicative.2 I M (narrowMul I M) rfl,
    ← narrowClass_multiplicative.2 L J (narrowMul L J) rfl,
    narrowClass_eq_iff_local]
  apply exists_congr
  intro x
  rw [← mul_div_assoc, div_eq_div_iff hM hJ]
  simp only [narrowMul, FractionalIdeal.coeIdeal_mul, mul_assoc]

/-- Every fractional class has an integral representative prime to the
modulus. The principal multiplier is totally positive and congruent to one. -/
theorem narrowFraction_representative (I J : PrimeToIdeal q) :
    ∃ L : PrimeToIdeal q, ∃ x : Kˣ, NarrowLocal q x ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * L.val = (I.val : FractionalIdeal (𝓞 K)⁰ K) / (J.val : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨L, hL⟩ := narrowClass_surjective q (narrowClass I / narrowClass J)
  let M : PrimeToIdeal q := ⟨1, one_ne_zero, isCoprime_one_left⟩
  have h : narrowClass I / narrowClass J = narrowClass L / narrowClass M := by
    rw [narrowClass_multiplicative.1 M rfl, div_one, hL]
  obtain ⟨x, hx, he⟩ := narrowFraction_eq_iff.mp h
  rw [show (M.val : FractionalIdeal (𝓞 K)⁰ K) = 1 from FractionalIdeal.coeIdeal_eq_one.mpr rfl, div_one] at he
  exact ⟨L, x, hx, he⟩

end Manin
