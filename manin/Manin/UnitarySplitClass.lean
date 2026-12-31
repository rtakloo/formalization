import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Conj

/-! §19. Rational primes in the identity Frobenius class. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped Classical

variable (E : Type) [Field E] [NumberField E]

def unitarySplit (E : Type) [Field E] [NumberField E] : Set ℕ :=
  {p | Nat.Prime p ∧ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E}

def unitaryClassPrimes (σ : ℕ → (E ≃ₐ[ℚ] E)) (g : E ≃ₐ[ℚ] E) : Set ℕ :=
  {p | Nat.Prime p ∧ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 E) = 1 ∧ IsConj (σ p) g}

def UnitaryFrobOrders (σ : ℕ → (E ≃ₐ[ℚ] E)) : Prop :=
  ∀ p : ℕ, p.Prime → (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 E) = 1 →
    orderOf (σ p) = (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 E)

variable [IsGalois ℚ E]

private theorem fundamental {p : ℕ} (hp : p.Prime) :
    let P := Ideal.span {(p : ℤ)}
    (P.primesOver (𝓞 E)).ncard * (P.ramificationIdxIn (𝓞 E) * P.inertiaDegIn (𝓞 E)) =
      Module.finrank ℚ E := by
  have hn : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h := mt Ideal.span_singleton_eq_bot.mp hn
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal h
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn h (𝓞 E) ℚ E

theorem unitary_identity_primes {σ : ℕ → (E ≃ₐ[ℚ] E)} (h : UnitaryFrobOrders E σ) :
    unitaryClassPrimes E σ 1 = unitarySplit E := by
  ext p
  constructor
  · rintro ⟨hp, he, hg⟩
    have hf := (h p hp he).symm.trans (orderOf_eq_one_iff.mpr (isConj_one_left.mp hg))
    refine ⟨hp, ?_⟩
    simpa only [he, hf, mul_one] using fundamental E hp
  · rintro ⟨hp, hd⟩
    have he := fundamental E hp
    dsimp only at he
    rw [hd] at he
    have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
    have hh := Nat.eq_one_of_dvd_one (dvd_of_mul_right_eq _ (Nat.eq_of_mul_eq_mul_left hpos
      (he.trans (mul_one _).symm)))
    rw [hh, one_mul] at he
    exact ⟨hp, hh, isConj_one_left.mpr (orderOf_eq_one_iff.mp ((h p hp hh).trans
      (Nat.eq_of_mul_eq_mul_left Module.finrank_pos (he.trans (mul_one _).symm))))⟩

theorem unitary_degree_one_primes (hd : Module.finrank ℚ E = 1) :
    unitarySplit E = {p | p.Prime} := by
  ext p
  refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
  have h := fundamental E hp
  rw [hd] at h ⊢
  exact Nat.eq_one_of_dvd_one ⟨_, h.symm⟩

noncomputable def unitaryClassDensity (g : E ≃ₐ[ℚ] E) : ℝ :=
  ((Finset.univ.filter (fun h => IsConj h g)).card : ℝ) / Fintype.card (E ≃ₐ[ℚ] E)

theorem unitary_identity_density :
    unitaryClassDensity E 1 = (Module.finrank ℚ E : ℝ)⁻¹ := by
  have he : (Finset.univ.filter (fun h : E ≃ₐ[ℚ] E => IsConj h 1)) = {1} := by
    ext
    simp [isConj_one_left]
  rw [unitaryClassDensity, he, IsGalois.card_aut_eq_finrank]
  simp

end Manin
