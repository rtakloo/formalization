import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.NumberTheory.Padics.RingHoms

/-! Lemma 6.3. The regular factor in the normal parameter preserves congruences
on the residue disk of zero. Only values at multiples of p are used. -/

namespace Manin

variable {p : ℕ} [Fact p.Prime] {b : ℤ_[p] → ℤ_[p]}

/-- Preservation of ring congruences on the disk pℤₚ. -/
def PadicNumerator (b : ℤ_[p] → ℤ_[p]) : Prop :=
  ∀ (R : Type) [CommRing R] (π : ℤ_[p] →+* R) (w z : ℤ_[p]),
    π (p * w) = π (p * z) → π (b (p * w)) = π (b (p * z))

theorem padic_numerator_polynomial (P : Polynomial ℤ_[p]) :
    PadicNumerator (fun x => P.eval x) := by
  intro R _ π w z h
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, h]

/-- The reduction is independent of the normal unit. -/
theorem padic_numerator_residue (hb : PadicNumerator b) (w : ℤ_[p]) :
    PadicInt.toZMod (b (p * w)) = PadicInt.toZMod (b 0) := by
  have h := hb _ PadicInt.toZMod w 0 (by rw [map_mul, map_natCast, ZMod.natCast_self,
    zero_mul, mul_zero, map_zero])
  simpa only [mul_zero] using h

/-- A unit denominator at zero stays invertible throughout the disk. -/
theorem padic_numerator_isUnit (hb : PadicNumerator b) (hu : IsUnit (b 0)) (w : ℤ_[p]) :
    IsUnit (b (p * w)) := by
  rw [← IsLocalRing.not_mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    padic_numerator_residue hb]
  exact (hu.map PadicInt.toZMod).ne_zero

/-- A regular quotient on the disk, specified without choosing any inverse. -/
theorem padic_numerator_rational (P Q : Polynomial ℤ_[p]) (hu : IsUnit (Q.eval 0))
    (he : ∀ w : ℤ_[p], b (p * w) * Q.eval (p * w) = P.eval (p * w)) :
    PadicNumerator b := by
  intro R _ π w z h
  have hP := padic_numerator_polynomial P R π w z h
  have hQ := padic_numerator_polynomial Q R π w z h
  have hunit : IsUnit (Q.eval (p * w)) :=
    padic_numerator_isUnit (b := fun x => Q.eval x) (padic_numerator_polynomial Q) hu w
  apply (hunit.map π).mul_right_cancel
  rw [← map_mul, he w, hP, hQ, ← map_mul, he z]

/-- Arbitrary translations of the last digit leave the numerator unchanged. -/
theorem padic_numerator_shift_mul (hb : PadicNumerator b) {m : ℕ} (hm : 0 < m)
    (w u : ℤ_[p]) :
    PadicInt.toZModPow m (b (p * (w + (p : ℤ_[p]) ^ (m - 1) * u))) =
      PadicInt.toZModPow m (b (p * w)) := by
  apply hb
  have hp : PadicInt.toZModPow m ((p : ℤ_[p]) ^ m) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [mul_add, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm,
    map_add, map_mul _ ((p : ℤ_[p]) ^ m), hp, zero_mul, add_zero]

theorem padic_numerator_shift (hb : PadicNumerator b) {m : ℕ} (hm : 0 < m) (w : ℤ_[p]) :
    PadicInt.toZModPow m (b (p * (w + (p : ℤ_[p]) ^ (m - 1)))) =
      PadicInt.toZModPow m (b (p * w)) := by
  simpa only [mul_one] using padic_numerator_shift_mul hb hm w 1

end Manin
