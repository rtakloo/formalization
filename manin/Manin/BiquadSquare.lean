import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum

/-! Example 9.3. Square classes detected by reduction and by the parity
of the additive valuation. The norm form of Hensel's lemma also applies
at 2, where a simple-root criterion modulo 2 would be insufficient. -/

namespace Manin
open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem biquad_square_hensel {x a : ℤ_[p]} (h : ‖a ^ 2 - x‖ < ‖2 * a‖ ^ 2) :
    IsSquare (x : ℚ_[p]) := by
  let F : Polynomial ℤ_[p] := X ^ 2 - C x
  have hf : ‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2 := by
    simpa only [F,derivative_sub,derivative_X_sq,derivative_C,sub_zero,
      eval_sub,eval_pow,eval_X,eval_C,eval_mul] using h
  obtain ⟨z,hz,_⟩ := hensels_lemma hf
  have he : z ^ 2 = x := sub_eq_zero.mp (by
    simpa only [F,eval_sub,eval_pow,eval_X,eval_C] using hz)
  exact (isSquare_iff_exists_sq _).mpr ⟨(z : ℚ_[p]),by rw [← PadicInt.coe_pow,he]⟩

theorem biquad_zero_residue (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

theorem biquad_square_lift {a : ℕ} (h2 : (2 : ZMod p) ≠ 0)
    (ha : (a : ZMod p) ≠ 0) (hs : IsSquare (a : ZMod p)) :
    IsSquare (a : ℚ_[p]) := by
  obtain ⟨x,hx⟩ := hs.exists_sq
  have hx0 : x ≠ 0 := by
    intro h
    exact ha (by rw [hx,h,zero_pow two_ne_zero])
  let y : ℤ_[p] := x.val
  have hy : PadicInt.toZMod y = x := by
    rw [show y = (x.val : ℤ_[p]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have hd : ‖2 * y‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    change ¬ ‖2 * y‖ < 1
    rw [← biquad_zero_residue,map_mul,map_ofNat,hy]
    exact mul_ne_zero h2 hx0
  rw [← PadicInt.coe_natCast]
  apply biquad_square_hensel (a := y)
  rw [hd,one_pow,← biquad_zero_residue,map_sub,map_pow,hy,map_natCast,hx,sub_self]

theorem biquad_square_reduce {a : ℕ} (hs : IsSquare (a : ℚ_[p])) :
    IsSquare (a : ZMod p) := by
  obtain ⟨y,hy⟩ := hs.exists_sq
  have hn : ‖y‖ ≤ 1 := by
    have h : ‖(a : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (a : ℤ_[p])
    rw [hy,norm_pow] at h
    exact le_of_not_gt fun h' => (not_lt_of_ge h) (one_lt_pow₀ h' two_ne_zero)
  let z : ℤ_[p] := ⟨y,hn⟩
  have he : (a : ℤ_[p]) = z ^ 2 := by
    apply Subtype.ext
    exact hy
  have hr := congrArg PadicInt.toZMod he
  rw [map_natCast,map_pow] at hr
  exact (isSquare_iff_exists_sq _).mpr ⟨_,hr⟩

theorem biquad_valuation_one_nonsquare {x : ℚ_[p]} (hx : x.valuation = 1) :
    ¬ IsSquare x := by
  intro hs
  obtain ⟨y,hy⟩ := hs.exists_sq
  rw [hy,Padic.valuation_pow,Nat.cast_ofNat] at hx
  omega

theorem biquad_square_units {a b : ℕ} (h2 : (2 : ZMod p) ≠ 0)
    (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    IsSquare (a : ℚ_[p]) ∨ IsSquare (b : ℚ_[p]) ∨ IsSquare ((a : ℚ_[p]) * b) := by
  by_cases h₁ : IsSquare (a : ZMod p)
  · exact Or.inl (biquad_square_lift h2 ha h₁)
  by_cases h₂ : IsSquare (b : ZMod p)
  · exact Or.inr (Or.inl (biquad_square_lift h2 hb h₂))
  have hab : IsSquare ((a : ZMod p) * b) := by
    apply (quadraticChar_one_iff_isSquare (mul_ne_zero ha hb)).mp
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr h₁,
      quadraticChar_neg_one_iff_not_isSquare.mpr h₂,neg_mul_neg,one_mul]
  right
  right
  rw [← Nat.cast_mul]
  apply biquad_square_lift h2
  · rw [Nat.cast_mul]
    exact mul_ne_zero ha hb
  · rw [Nat.cast_mul]
    exact hab

end Manin
