import Manin.PadicCoset
import Manin.PadicParameters
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Proposition 9.2, Step 4. On a fixed slice the correction c is
constant. A coset of the integers determines a single leading residue,
and in depth one the correction rotates the finite character. -/

namespace Manin

variable {p m : ℕ} [Fact p.Prime] {X Z : Type*}

/-- Integrality and the common reduction on each residue ball. -/
def RelativeResidue (f : X → ℚ_[p]) (c : ℚ_[p]) (m : ℕ)
    (D : Z → Set X) (L : Z → ZMod p) : Prop :=
  ∀ z, ∀ x ∈ D z, ∃ a : ℤ_[p],
    (a : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f x - c) ∧ PadicInt.toZMod a = L z

variable {f : X → ℚ_[p]} {c : ℚ_[p]} {D : Z → Set X} {L : Z → ZMod p}

theorem relative_residue_value (h : RelativeResidue f c m D L) (z : Z) (x : X)
    (hx : x ∈ D z) :
    ∃ a : ℤ_[p], f x - c = (a : ℚ_[p]) / (p : ℚ_[p]) ^ m ∧ PadicInt.toZMod a = L z := by
  obtain ⟨a,ha,hL⟩ := h z x hx
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨a, (eq_div_iff (pow_ne_zero m hp)).mpr ?_, hL⟩
  rw [ha, mul_comm]

theorem relative_residue_coset (hm : 0 < m) (h : RelativeResidue f c m D L) (u : ℚ_[p]) :
    ∃ b : ZMod p, ∀ z, ∀ x ∈ D z, f x - u ∈ (PadicInt.subring p).toAddSubgroup → L z = b := by
  by_cases hu : ∃ w, ∃ y ∈ D w, f y - u ∈ (PadicInt.subring p).toAddSubgroup
  · obtain ⟨w,y,hy,hyu⟩ := hu
    obtain ⟨b,hb,hbL⟩ := relative_residue_value h w y hy
    refine ⟨L w, ?_⟩
    intro z x hx hxu
    obtain ⟨a,ha,haL⟩ := relative_residue_value h z x hx
    have he : (f x - c) - (f y - c) ∈ (PadicInt.subring p).toAddSubgroup := by
      simpa only [sub_sub_sub_cancel_right] using
        (PadicInt.subring p).toAddSubgroup.sub_mem hxu hyu
    rw [ha,hb] at he
    exact haL.symm.trans ((padic_coset_toZMod hm (a := a) (b := b) he).trans hbL)
  · exact ⟨0,fun z x hx hxu => (hu ⟨z,x,hx,hxu⟩).elim⟩

theorem relative_residue_phase {θ : AddChar ℚ_[p] ℂ}
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (h : RelativeResidue f c 1 D L) :
    ∃ ψ : AddChar (ZMod p) ℂ, ψ ≠ 0 ∧ (∀ b, ‖ψ b‖ = 1) ∧
      ∀ z, ∀ x ∈ D z, θ (f x) = θ c * ψ (L z) := by
  obtain ⟨ψ,_,_,_,hne,_,_,hψ,_⟩ :=
    exists_padic_shell_parameters hθ (m := 1) Nat.zero_lt_one (Fact.out : p.Prime).one_lt
  refine ⟨ψ,hne,AddChar.norm_apply ψ,?_⟩
  intro z x hx
  obtain ⟨a,ha,hL⟩ := relative_residue_value h z x hx
  rw [pow_one] at ha
  rw [← hL,hψ,← ha,mul_comm,← AddChar.map_add_eq_mul,sub_add_cancel]

end Manin
