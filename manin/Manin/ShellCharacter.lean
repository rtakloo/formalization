import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic

/-! Lemma 6.3. Exact cancellation on the residue field of a good point. -/

namespace Manin

variable {k : Type*} [Field k] [Fintype k] {ψ : AddChar k ℂ} {a : k}

/-- An affine change with nonzero slope preserves the uniform sum on the full field. -/
theorem sum_shell_affine (hψ : ψ ≠ 0) (ha : a ≠ 0) (b : k) :
    (∑ u : k, ψ (b + a * u)) = 0 := by
  have hz : ∑ u : k, ψ u = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  exact (Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft b)) ψ).trans hz

variable [DecidableEq k]

/-- The map w ↦ a/w permutes the nonzero residues. The missing residue
zero contributes one to the complete character sum. -/
theorem sum_shell_inverse (hψ : ψ ≠ 0) (ha : a ≠ 0) :
    (∑ w : kˣ, ψ (a * (w : k)⁻¹)) = -1 := by
  have hz : ∑ u : k, ψ u = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  rw [Fintype.sum_eq_add_sum_subtype_ne ψ 0, AddChar.map_zero_eq_one] at hz
  refine (Fintype.sum_equiv
    (((Equiv.inv kˣ).trans (Equiv.mulLeft (Units.mk0 a ha))).trans unitsEquivNeZero)
    _ (fun u : {u : k // u ≠ 0} => ψ u.val) ?_).trans (eq_neg_of_add_eq_zero_right hz)
  intro w
  change ψ (a * (w : k)⁻¹) = ψ (a * ((w⁻¹ : kˣ) : k))
  rw [Units.val_inv_eq_inv_val]

theorem mean_shell_inverse (hψ : ψ ≠ 0) (ha : a ≠ 0) :
    (∑ w : kˣ, ψ (a * (w : k)⁻¹)) / (Fintype.card kˣ : ℂ) =
      -1 / ((Fintype.card k : ℂ) - 1) := by
  rw [sum_shell_inverse hψ ha, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem norm_mean_shell_inverse (hψ : ψ ≠ 0) (ha : a ≠ 0) :
    ‖(∑ w : kˣ, ψ (a * (w : k)⁻¹)) / (Fintype.card kˣ : ℂ)‖ =
      1 / ((Fintype.card k : ℝ) - 1) := by
  rw [sum_shell_inverse hψ ha, norm_div, norm_neg, norm_one, Complex.norm_natCast,
    Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end Manin
