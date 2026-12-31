import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-! Lemma 6.3. Reduction of a conductor-zero additive character at a split place. -/

namespace Manin

variable {p : ℕ} [Fact p.Prime] {θ : AddChar ℚ_[p] ℂ}
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)

include hθ

/-- At scale p⁻ᵐ the phase distinguishes precisely the residues modulo pᵐ. -/
theorem padic_shell_eq_iff (m : ℕ) (a b : ℤ_[p]) :
    θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) = θ ((b : ℚ_[p]) / (p : ℚ_[p]) ^ m) ↔
      PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← div_eq_one_iff_eq (θ.val_isUnit _).ne_zero, ← AddChar.map_sub_eq_div,
    ← sub_div, hθ, norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero m hp)), one_mul,
    padicNormE.norm_p_pow, ← PadicInt.coe_sub, ← PadicInt.norm_def,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

/-- The shell character exists and is faithful at every level, including level zero. -/
theorem exists_padic_shell_character (m : ℕ) :
    ∃ Ψ : AddChar (ZMod (p ^ m)) ℂ,
      (∀ a : ℤ, Ψ (a : ZMod (p ^ m)) = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) ∧
      (∀ a, Ψ a = 1 ↔ a = 0) ∧ Function.Injective Ψ := by
  have he (a b : ℤ) :
      θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) = θ ((b : ℚ_[p]) / (p : ℚ_[p]) ^ m) ↔
        (a : ZMod (p ^ m)) = b := by
    simpa only [PadicInt.coe_intCast, map_intCast] using
      padic_shell_eq_iff hθ m (a : ℤ_[p]) (b : ℤ_[p])
  let F : ZMod (p ^ m) → ℂ := fun x => θ (((ZMod.cast x : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ m)
  have hF (a : ℤ) : F a = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) :=
    (he _ _).mpr (ZMod.intCast_zmod_cast _)
  have hzero : F 0 = 1 := by
    simpa only [Int.cast_zero, zero_div, AddChar.map_zero_eq_one] using hF 0
  have hadd (x y) : F (x + y) = F x * F y := by
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    rw [← Int.cast_add, hF, hF, hF, Int.cast_add, add_div, AddChar.map_add_eq_mul]
  have hinj : Function.Injective F := by
    intro x y h
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    exact (he a b).mp ((hF a).symm.trans (h.trans (hF b)))
  exact ⟨⟨F, hzero, hadd⟩, hF, fun a =>
    ⟨fun ha => hinj (ha.trans hzero.symm), fun ha => ha ▸ hzero⟩, hinj⟩

/-- The same formula evaluates the shell at the reduction of any p-adic integer. -/
theorem padic_shell_toZModPow {m : ℕ} {Ψ : AddChar (ZMod (p ^ m)) ℂ}
    (hΨ : ∀ a : ℤ, Ψ (a : ZMod (p ^ m)) = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m))
    (a : ℤ_[p]) :
    Ψ (PadicInt.toZModPow m a) = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) := by
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (PadicInt.toZModPow m a)
  rw [← hb, hΨ]
  apply (padic_shell_eq_iff hθ m (b : ℤ_[p]) a).mpr
  rw [map_intCast, hb]

end Manin
