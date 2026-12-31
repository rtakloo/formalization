import Manin.PadicLastDigit
import Manin.PadicShell

/-! Lemma 6.3. Choose both finite characters from one local character. -/
namespace Manin

variable {p m : ℕ} [Fact p.Prime] {θ : AddChar ℚ_[p] ℂ}

theorem exists_padic_shell_parameters (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (hm : 0 < m) (hlt : m < p) :
    ∃ (ψ : AddChar (ZMod p) ℂ) (Ψ : AddChar (ZMod (p ^ m)) ℂ),
      (m : ZMod p) ≠ 0 ∧ (p : ZMod (p ^ m)) ^ m = 0 ∧ ψ ≠ 0 ∧
      (∀ u, ψ u = 1 → u = 0) ∧
      (∀ y, Ψ ((p : ZMod (p ^ m)) ^ (m - 1) * y) =
        ψ (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) y)) ∧
      (∀ a : ℤ_[p], ψ (PadicInt.toZMod a) = θ ((a : ℚ_[p]) / p)) ∧
      (∀ a : ℤ_[p], Ψ (PadicInt.toZModPow m a) = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) := by
  have h := exists_padic_shell_character hθ 1
  rw [pow_one p] at h
  simp only [pow_one] at h
  obtain ⟨ψ,hψ,hker,_⟩ := h
  obtain ⟨Ψ,hΨ,_⟩ := exists_padic_shell_character hθ m
  obtain ⟨ha,hb,hc,hd,he⟩ := padic_shell_parameters hm hlt hker hψ hΨ
  refine ⟨ψ,Ψ,ha,hb,hc,hd,he,?_,padic_shell_toZModPow hθ hΨ⟩
  intro a
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (PadicInt.toZMod a)
  rw [← hb,hψ]
  have hk : (b : ℤ_[p]) - a ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker,map_sub,map_intCast,hb,sub_self]
  have hg := (padic_shell_eq_iff hθ 1 (b : ℤ_[p]) a)
  rw [PadicInt.coe_intCast,pow_one] at hg
  apply hg.mpr
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hk
  exact hk

end Manin
