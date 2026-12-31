import Manin.BiquadSequence
import Manin.BiquadHOne
import Manin.BiquadPermutation
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.Group.Basic

/-! Example 9.3. The connecting map from invariant Picard classes
to the first cohomology of the integral character lattice. -/

namespace Manin
open Multiplicative

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

noncomputable def biquadFixedPicard : AddSubgroup P where
  carrier := {p | ∀ g, D.act g p = p}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro p q hp hq g
    exact (map_add (D.act g) p q).trans (congrArg₂ (· + ·) (hp g) (hq g))
  neg_mem' := by
    intro p hp g
    exact (map_neg (D.act g) p).trans (congrArg Neg.neg (hp g))

/-- Invariant boundary divisors map into the invariant Picard group. -/
noncomputable def biquadBoundaryImage : AddSubgroup (biquadFixedPicard D) where
  carrier := {p | ∃ z : S → ℤ, D.π z = p.val ∧
    ∀ (g : BiquadFour) (s : S), z ((ofAdd g)⁻¹ • s) = z s}
  zero_mem' := ⟨0, map_zero D.π, fun _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨u,hu,hi⟩ ⟨v,hv,hj⟩
    refine ⟨u+v, (map_add D.π u v).trans (congrArg₂ (· + ·) hu hv),fun g s => ?_⟩
    simp only [Pi.add_apply,hi,hj]
  neg_mem' := by
    rintro p ⟨u,hu,hi⟩
    refine ⟨-u, (map_neg D.π u).trans (congrArg Neg.neg hu),fun g s => ?_⟩
    simp only [Pi.neg_apply,hi]

/-- The graph of the connecting map before passage to coboundary classes. -/
def BiquadIndexLift (p : biquadFixedPicard D) (f : BiquadIntegralCrossed) : Prop :=
  ∃ z : S → ℤ, D.π z = p.val ∧ ∀ g s,
    D.L s (f.val g) = z ((ofAdd g)⁻¹ • s) - z s

theorem biquad_index_lift (p : biquadFixedPicard D) :
    ∃ f : BiquadIntegralCrossed, BiquadIndexLift D p f := by
  obtain ⟨z,hz⟩ := D.onto p.val
  have he (g : BiquadFour) : ∃ b : BiquadFour → ℤ, b 0 = 0 ∧ ∀ s,
      D.L s b = z ((ofAdd g)⁻¹ • s) - z s := by
    apply (D.zero ((fun s => z ((ofAdd g)⁻¹ • s)) - z)).mp
    rw [map_sub,D.map,hz,show D.act g p.val = p.val from p.property g,sub_self]
  choose f hf0 hf using he
  have hshift : BiquadShift f := by
    refine ⟨?_,hf0,?_⟩
    · have h : f 0 = 0 := by
        apply D.inj _ _ (hf0 0) rfl
        intro s
        rw [hf,map_zero (D.L s)]
        simp
      exact fun x => congrFun h x
    intro g h x
    have hh : f (g+h) = f g + (fun y => f h (y+g) - f h g) := by
      apply D.inj _ _ (hf0 _) (by simp [hf0])
      intro s
      rw [map_add,D.equiv s g (f h) (hf0 h),hf,hf,hf]
      change z ((ofAdd g * ofAdd h)⁻¹ • s) - z s = _
      rw [mul_inv_rev,mul_smul]
      abel
    exact congrFun hh x
  exact ⟨⟨f,hshift⟩,z,hz,hf⟩

theorem biquad_index_descend (f : BiquadIntegralCrossed) :
    ∃ p : biquadFixedPicard D, BiquadIndexLift D p f := by
  let F (g : Multiplicative BiquadFour) (s : S) := D.L s (f.val g.toAdd)
  have hc (g h : Multiplicative BiquadFour) (s : S) :
      F (g*h) s = F g s + F h (g⁻¹ • s) := by
    have he : f.val (g.toAdd+h.toAdd) =
        f.val g.toAdd + (fun x => f.val h.toAdd (x+g.toAdd) - f.val h.toAdd g.toAdd) :=
      funext (f.property.2.2 _ _)
    change D.L s (f.val (g.toAdd+h.toAdd)) = _
    rw [he,map_add,D.equiv s g.toAdd (f.val h.toAdd) (f.property.2.1 _)]
    rfl
  obtain ⟨z,hz⟩ := biquad_permutation_split hc
  have he (g : BiquadFour) (s : S) :
      D.L s (f.val g) = z ((ofAdd g)⁻¹ • s) - z s := hz (ofAdd g) s
  have hi (g : BiquadFour) : D.act g (D.π z) = D.π z := by
    rw [← D.map,← sub_eq_zero,← map_sub]
    exact (D.zero _).mpr ⟨f.val g,f.property.2.1 g,he g⟩
  exact ⟨⟨D.π z,hi⟩,z,rfl,he⟩

end Manin
