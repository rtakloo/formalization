import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

/-! Lemma 6.3. The last digit of the level-m character has the
additive character induced by the same local character at order one. -/
namespace Manin

variable {p m : ℕ} [hp : Fact p.Prime] {θ : AddChar ℚ_[p] ℂ}
    {ψ : AddChar (ZMod p) ℂ} {Ψ : AddChar (ZMod (p ^ m)) ℂ}

theorem padic_last_digit (hm : 0 < m) (π : ZMod (p ^ m) →+* ZMod p)
    (hψ : ∀ a : ℤ, ψ a = θ ((a : ℚ_[p]) / p))
    (hΨ : ∀ a : ℤ, Ψ a = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) (y : ZMod (p ^ m)) :
    Ψ ((p : ZMod (p ^ m)) ^ (m - 1) * y) = ψ (π y) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
  have he : (p : ZMod (p ^ m)) ^ (m - 1) * a =
      (((p : ℤ) ^ (m - 1) * a : ℤ) : ZMod (p ^ m)) := by push_cast; rfl
  rw [he,hΨ,map_intCast,hψ,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  congr 1
  have hn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hm' : (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (m - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hm', mul_comm (p ^ (m - 1) : ℚ_[p]) (a : ℚ_[p]), mul_comm _ (p : ℚ_[p]),
    mul_div_mul_right _ _ (pow_ne_zero _ hn)]

theorem padic_shell_parameters (hm : 0 < m) (hlt : m < p)
    (hker : ∀ a, ψ a = 1 ↔ a = 0) (hψ : ∀ a : ℤ, ψ a = θ ((a : ℚ_[p]) / p))
    (hΨ : ∀ a : ℤ, Ψ a = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) :
    (m : ZMod p) ≠ 0 ∧ (p : ZMod (p ^ m)) ^ m = 0 ∧ ψ ≠ 0 ∧
      (∀ u, ψ u = 1 → u = 0) ∧
      (∀ y, Ψ ((p : ZMod (p ^ m)) ^ (m - 1) * y) =
        ψ (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) y)) := by
  refine ⟨?_,?_,?_,fun u => (hker u).mp,padic_last_digit hm _ hψ hΨ⟩
  · exact fun h => (not_le.mpr hlt) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff _ p m).mp h))
  · rw [← Nat.cast_pow, CharP.cast_eq_zero_iff _ (p ^ m)]
  · intro h
    exact one_ne_zero ((hker 1).mp (by rw [h]; rfl))

end Manin
