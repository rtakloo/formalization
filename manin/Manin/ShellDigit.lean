import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Tactic.Ring

/-! Lemma 6.3. Last-digit variation of the inverse power on a unit.
In ℤ/p^m with m > 1 every shift by a multiple of p^(m-1) has square zero. -/

namespace Manin

variable {R : Type*} [CommRing R] {δ ε : R}

/-- The last-place increment has square zero modulo the m-th power. -/
theorem shellDigit_square_zero {p : R} {m : ℕ} (hm : 1 < m) (hp : p ^ m = 0) :
    (p ^ (m - 1)) ^ 2 = 0 := by
  rw [← pow_mul]
  exact pow_eq_zero_of_le (by omega : m ≤ (m - 1) * 2) hp

theorem shellDigit_inverse (w : Rˣ) (hδ : δ ^ 2 = 0) :
    ((w : R) + δ) * ((↑w⁻¹ : R) * (1 - (↑w⁻¹ : R) * δ)) = 1 := by
  rw [← mul_assoc, add_mul, Units.mul_inv, mul_comm δ, ← sq_sub_sq, one_pow,
    mul_pow, hδ, mul_zero, sub_zero]

/-- The perturbed unit, with an explicit inverse. -/
noncomputable def shellDigitUnit (w : Rˣ) (hδ : δ ^ 2 = 0) : Rˣ where
  val := (w : R) + δ
  inv := (↑w⁻¹ : R) * (1 - (↑w⁻¹ : R) * δ)
  val_inv := shellDigit_inverse w hδ
  inv_val := (mul_comm _ _).trans (shellDigit_inverse w hδ)

theorem shellDigitUnit_val (w : Rˣ) (hδ : δ ^ 2 = 0) :
    (shellDigitUnit w hδ : R) = w + δ := rfl

theorem shellDigit_pow_one_sub (hδ : δ ^ 2 = 0) (m : ℕ) :
    (1 - δ) ^ m = 1 - (m : R) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 - ((m : R) + 1) * δ + m * δ ^ 2 := by ring
      _ = _ := by rw [hδ, mul_zero, add_zero]

/-- Negative powers are written as powers of the inverse unit. -/
theorem shellDigit_inverse_pow (w : Rˣ) (hδ : δ ^ 2 = 0) (m : ℕ) :
    (↑(shellDigitUnit w hδ)⁻¹ : R) ^ m - (↑w⁻¹ : R) ^ m =
      -(m : R) * (↑w⁻¹ : R) ^ (m + 1) * δ := by
  have he : ((↑w⁻¹ : R) * δ) ^ 2 = 0 := by rw [mul_pow, hδ, mul_zero]
  change ((↑w⁻¹ : R) * (1 - (↑w⁻¹ : R) * δ)) ^ m - _ = _
  rw [mul_pow, shellDigit_pow_one_sub he, pow_succ]
  ring

theorem shellDigit_weighted_inverse_pow (w : Rˣ) (hδ : δ ^ 2 = 0) (m : ℕ) (f₀ : R) :
    f₀ * (↑(shellDigitUnit w hδ)⁻¹ : R) ^ m - f₀ * (↑w⁻¹ : R) ^ m =
      -(m : R) * f₀ * (↑w⁻¹ : R) ^ (m + 1) * δ := by
  rw [← mul_sub, shellDigit_inverse_pow w hδ]
  ring

/-- The free last digit u enters affinely. -/
theorem shellDigit_affine (w : Rˣ) (hε : ε ^ 2 = 0) (m : ℕ) (f₀ u : R) :
    let hδ : (ε * u) ^ 2 = 0 := by rw [mul_pow, hε, zero_mul]
    f₀ * (↑(shellDigitUnit w hδ)⁻¹ : R) ^ m =
      f₀ * (↑w⁻¹ : R) ^ m + ε * (-(m : R) * f₀ * (↑w⁻¹ : R) ^ (m + 1) * u) := by
  intro hδ
  rw [← sub_eq_iff_eq_add', shellDigit_weighted_inverse_pow w hδ]
  ring

/-- After reduction, no unit factors disappear. The only required
nonvanishing inputs are the pole order and the regular factor. -/
theorem shellDigit_slope_ne_zero {k : Type*} [Field k] (π : R →+* k) (w : Rˣ)
    {m : ℕ} {f₀ : R} (hm : (m : k) ≠ 0) (hf : π f₀ ≠ 0) :
    π (-(m : R) * f₀ * (↑w⁻¹ : R) ^ (m + 1)) ≠ 0 := by
  have hw : π (↑w⁻¹ : R) ≠ 0 := ((w⁻¹).isUnit.map π).ne_zero
  rw [map_mul, map_mul, map_neg, map_natCast, map_pow]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm) hf) (pow_ne_zero _ hw)

end Manin
