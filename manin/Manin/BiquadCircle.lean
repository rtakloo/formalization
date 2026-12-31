import Mathlib.Topology.Instances.AddCircle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Example 9.3. Halves and points of order dividing two in ℚ/ℤ. -/
namespace Manin

abbrev BiquadCircle := AddCircle (1 : ℚ)

theorem biquad_half (z : BiquadCircle) : ∃ u, u+u = z := by
  refine QuotientAddGroup.induction_on z (fun x => ?_)
  refine ⟨((x/2 : ℚ) : BiquadCircle),?_⟩
  rw [← AddCircle.coe_add, show x/2+x/2 = x by ring]

theorem biquad_circle_two :
    Nat.card {t : BiquadCircle // t + t = 0} = 2 := by
  let v : BiquadCircle := ((1/2 : ℚ) : BiquadCircle)
  have hv : v+v = 0 := by
    rw [show v = ((1/2 : ℚ) : BiquadCircle) from rfl,← AddCircle.coe_add,
      show (1/2 : ℚ)+1/2 = 1 by norm_num,AddCircle.coe_period]
  have hn : v ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ) (x := 1/2)).mp h
    rw [zsmul_eq_mul,mul_one] at hn
    have h₁ : 0 < n := by exact_mod_cast (show (0 : ℚ) < n by linarith)
    have h₂ : n < 1 := by exact_mod_cast (show (n : ℚ) < 1 by linarith)
    omega
  have hex (t : BiquadCircle) : t+t = 0 → t = 0 ∨ t = v := by
    refine QuotientAddGroup.induction_on t (fun x hx => ?_)
    change (↑(x+x) : BiquadCircle) = 0 at hx
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hx
    rw [zsmul_eq_mul,mul_one] at hn
    have hn' : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases hn' with h|h
    · left
      apply (AddCircle.coe_eq_zero_iff _).mpr
      refine ⟨n/2,?_⟩
      have h' : (n : ℚ) = 2*((n/2 : ℤ) : ℚ) := by exact_mod_cast h
      rw [zsmul_eq_mul,mul_one]
      linarith
    · right
      apply sub_eq_zero.mp
      change (↑(x-1/2) : BiquadCircle) = 0
      apply (AddCircle.coe_eq_zero_iff _).mpr
      refine ⟨n/2,?_⟩
      have h' : (n : ℚ) = 2*((n/2 : ℤ) : ℚ)+1 := by exact_mod_cast h
      rw [zsmul_eq_mul,mul_one]
      linarith
  let f : Bool → {t : BiquadCircle // t+t = 0} := fun b =>
    if b then ⟨v,hv⟩ else ⟨0,zero_add _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      cases a <;> cases b
      · rfl
      · exact (hn he.symm).elim
      · exact (hn he).elim
      · rfl
    · rintro ⟨t,ht⟩
      rcases hex t ht with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]
  rfl

end Manin
