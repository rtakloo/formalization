import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Group.Measure

/-! Lemma 6.3. The translation of the last digit preserves each residue
fiber and lifts from the finite ring to a permutation of the p-adic units. -/

namespace Manin

open MeasureTheory

variable {p m : ℕ} [Fact p.Prime]

theorem padic_unit_iff_residue {x : ℤ_[p]} : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.not_mem_maximalIdeal, ← PadicInt.ker_toZMod]
  rfl

theorem padic_add_unit_of_zero_residue (x : ℤ_[p]ˣ) {δ : ℤ_[p]} (hδ : PadicInt.toZMod δ = 0) :
    IsUnit ((x : ℤ_[p]) + δ) := by
  rw [padic_unit_iff_residue, map_add, hδ, add_zero]
  exact padic_unit_iff_residue.mp x.isUnit

theorem padic_shift_zero (p : ℕ) [Fact p.Prime] (hm : 1 < m) :
    PadicInt.toZMod ((p : ℤ_[p]) ^ (m - 1)) = 0 := by
  rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (Nat.sub_pos_of_lt hm).ne']

noncomputable def padicDigitShift (p : ℕ) [Fact p.Prime] (hm : 1 < m) :
    Equiv.Perm ℤ_[p]ˣ where
  toFun x := (padic_add_unit_of_zero_residue x (padic_shift_zero p hm)).unit
  invFun x := (padic_add_unit_of_zero_residue x
    (show PadicInt.toZMod (-((p : ℤ_[p]) ^ (m - 1))) = 0 by
      rw [map_neg, padic_shift_zero p hm, neg_zero])).unit
  left_inv x := Units.ext (add_neg_cancel_right (x : ℤ_[p]) ((p : ℤ_[p]) ^ (m - 1)))
  right_inv x := Units.ext (neg_add_cancel_right (x : ℤ_[p]) ((p : ℤ_[p]) ^ (m - 1)))

theorem padicDigitShift_apply (hm : 1 < m) (x : ℤ_[p]ˣ) :
    (padicDigitShift p hm x : ℤ_[p]) = (x : ℤ_[p]) + (p : ℤ_[p]) ^ (m - 1) := rfl

theorem padicDigitShift_residue (hm : 1 < m) (x : ℤ_[p]ˣ) :
    PadicInt.toZMod (padicDigitShift p hm x : ℤ_[p]) = PadicInt.toZMod (x : ℤ_[p]) := by
  rw [padicDigitShift_apply, map_add, padic_shift_zero p hm, add_zero]

theorem padicDigitShift_mod_pow (hm : 1 < m) (x : ℤ_[p]ˣ) :
    PadicInt.toZModPow m (padicDigitShift p hm x : ℤ_[p]) =
      PadicInt.toZModPow m (x : ℤ_[p]) + (p : ZMod (p^m)) ^ (m - 1) := by
  rw [padicDigitShift_apply, map_add, map_pow, map_natCast]

/-- Invariance on the additive ambient group suffices even on a single
residue fiber. No finiteness, normalization, or choice of Haar scale is needed. -/
theorem padic_shift_preserving [MeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddLeftInvariant] (hm : 1 < m) (b : ZMod p) :
    MeasurePreserving (fun x : ℤ_[p] => x + (p : ℤ_[p]) ^ (m - 1))
      (μ.restrict {x | PadicInt.toZMod x = b}) (μ.restrict {x | PadicInt.toZMod x = b}) := by
  let δ := (p : ℤ_[p]) ^ (m - 1)
  have he : (fun x => δ + x) ⁻¹' {x | PadicInt.toZMod x = b} =
      {x | PadicInt.toZMod x = b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, map_add, δ, padic_shift_zero p hm, zero_add]
  have h := (measurePreserving_add_left μ δ).restrict_preimage_emb
    (measurableEmbedding_addLeft δ) {x | PadicInt.toZMod x = b}
  rw [he] at h
  simpa only [δ, add_comm] using h

end Manin
