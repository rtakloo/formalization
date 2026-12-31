import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-! Example 9.3. For a left action of G on S the induced left
action on functions sends b to x ↦ b (g⁻¹ • x). Stabilizer values
detect whether a crossed homomorphism is principal. -/

namespace Manin

variable {G S A : Type*} [Group G] [MulAction G S] [AddCommGroup A]

theorem biquad_permutation_iff {f : G → S → A}
    (hf : ∀ g h x, f (g*h) x = f g x + f h (g⁻¹ • x)) :
    (∃ b : S → A, ∀ g x, f g x = b (g⁻¹ • x) - b x) ↔
      ∀ g x, g • x = x → f g x = 0 := by
  constructor
  · rintro ⟨b,hb⟩ g x h
    rw [hb, inv_smul_eq_iff.mpr h.symm, sub_self]
  · intro hs
    let q : S → Quotient (MulAction.orbitRel G S) := Quotient.mk _
    let r (x : S) : S := (q x).out
    have hr (x : S) : ∃ k : G, k • r x = x := by
      have he : Quotient.mk (MulAction.orbitRel G S) x =
          Quotient.mk (MulAction.orbitRel G S) (r x) := (Quotient.out_eq (q x)).symm
      exact Quotient.exact he
    let k (x : S) : G := Classical.choose (hr x)
    have hk (x : S) : k x • r x = x := Classical.choose_spec (hr x)
    refine ⟨fun x => -f (k x) x, fun g x => ?_⟩
    have hq : q (g⁻¹ • x) = q x := Quotient.sound
      (show MulAction.orbitRel G S (g⁻¹ • x) x from ⟨g⁻¹,rfl⟩)
    have hre : r x = r (g⁻¹ • x) := congrArg Quotient.out hq.symm
    let a := g * k (g⁻¹ • x) * (k x)⁻¹
    have ha : a • x = x := by
      have hki : (k x)⁻¹ • x = r x := inv_smul_eq_iff.mpr (hk x).symm
      dsimp only [a]
      rw [mul_smul, hki, hre, mul_smul, hk, smul_inv_smul]
    have he := hf a (k x) x
    rw [hs a x ha, inv_smul_eq_iff.mpr ha.symm, zero_add] at he
    have hmul : a * k x = g * k (g⁻¹ • x) := by
      dsimp only [a]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hmul, hf] at he
    change f g x = -f (k (g⁻¹ • x)) (g⁻¹ • x) - -f (k x) x
    rw [← he]
    abel

theorem biquad_permutation_split [Finite G] [IsAddTorsionFree A] {f : G → S → A}
    (hf : ∀ g h x, f (g*h) x = f g x + f h (g⁻¹ • x)) :
    ∃ b : S → A, ∀ g x, f g x = b (g⁻¹ • x) - b x := by
  apply (biquad_permutation_iff hf).mpr
  intro g x hx
  have hp (n : ℕ) : f (g ^ n) x = n • f g x + f 1 x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', hf, inv_smul_eq_iff.mpr hx.symm, ih, succ_nsmul]
      abel
  have h := hp (orderOf g)
  rw [pow_orderOf_eq_one] at h
  apply nsmul_right_injective (orderOf_pos g).ne'
  change orderOf g • f g x = orderOf g • (0 : A)
  have hz : orderOf g • (0 : A) = 0 := by simp
  rw [hz]
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

end Manin
