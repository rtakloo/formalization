import Mathlib.NumberTheory.Padics.RingHoms

/-! Lemma 6.3. Residues of integral numerators in a shell of positive depth. -/

namespace Manin

variable {p m : ℕ} [Fact p.Prime]

/-- Two scaled numerators in the same integral coset have the same residue. -/
theorem padic_coset_toZMod (hm : 0 < m) {a b : ℤ_[p]}
    (h : ‖(a : ℚ_[p]) / (p : ℚ_[p]) ^ m - (b : ℚ_[p]) / (p : ℚ_[p]) ^ m‖ ≤ 1) :
    PadicInt.toZMod a = PadicInt.toZMod b := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero m hp)), one_mul,
    padicNormE.norm_p_pow, ← PadicInt.coe_sub, ← PadicInt.norm_def,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h
  obtain ⟨x, hx⟩ := h
  rw [← sub_eq_zero, ← map_sub, hx, map_mul, map_pow, map_natCast,
    ZMod.natCast_self, zero_pow hm.ne', zero_mul]

/-- Reduction commutes with multiplication by a negative power of a unit. -/
theorem padic_toZMod_mul_inv_pow (a : ℤ_[p]) (w : ℤ_[p]ˣ) (m : ℕ) :
    PadicInt.toZMod (a * (↑w⁻¹ : ℤ_[p]) ^ m) =
      PadicInt.toZMod a * (PadicInt.toZMod (w : ℤ_[p]))⁻¹ ^ m := by
  rw [map_mul, map_pow, map_units_inv]

end Manin
