import Manin.BiquadSequence
import Manin.ExampleKernel
import Mathlib.Topology.LocallyConstant.Basic

/-! Example 9.3. Descent of locally constant crossed homomorphisms
into the discrete torsion-free Picard lattice along the sign map. -/
namespace Manin
open Multiplicative

variable {S P G : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P) [Group G] [TopologicalSpace G]
    (q : G →* Multiplicative BiquadFour)

abbrev BiquadContinuousCrossed :=
  {f : G → P // IsLocallyConstant f ∧ ∀ g h, f (g*h) = f g + D.act (q g).toAdd (f h)}

noncomputable def biquadContinuousClasses : Setoid (BiquadContinuousCrossed D q) where
  r f h := ∃ p : P, ∀ g, f.val g - h.val g = D.act (q g).toAdd p - p
  iseqv := by
    constructor
    · exact fun f => ⟨0,fun g => by simp⟩
    · rintro f h ⟨p,hp⟩
      refine ⟨-p,fun g => ?_⟩
      rw [map_neg,← neg_sub (f.val g) (h.val g),hp]
      abel
    · rintro f h k ⟨p,hp⟩ ⟨r,hr⟩
      refine ⟨p+r,fun g => ?_⟩
      rw [map_add,← sub_add_sub_cancel (f.val g) (h.val g) (k.val g),hp,hr]
      abel

variable (hq : IsLocallyConstant q) (hs : Function.Surjective q)

noncomputable def biquadPull (hq : IsLocallyConstant q) (f : BiquadPicardCrossed D) :
    BiquadContinuousCrossed D q := by
  refine ⟨fun g => f.val (q g).toAdd,hq.comp (fun a => f.val a.toAdd),fun g h => ?_⟩
  simp only [map_mul]
  exact f.property.2 (q g).toAdd (q h).toAdd

variable [CompactSpace G] [NoZeroSMulDivisors ℤ P]

theorem biquad_picard_fiber (f : BiquadContinuousCrossed D q)
    (g h : G) (he : q g = q h) : f.val g = f.val h := by
  let k := g*h⁻¹
  have hk : q k = 1 := by simp [k,he]
  have ha (p : P) : D.act (q k).toAdd p = p := by rw [hk]; exact biquad_action_zero D p
  have hf := example_cocycle_kernel f.property.1.range_finite k
    (fun z => by rw [f.property.2,ha])
  have H := f.property.2 k h
  rwa [hf,ha,zero_add,show k*h = g by simp [k]] at H

include hs in
theorem biquad_pull_bijective : Function.Bijective (biquadPull D q hq) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext t
    obtain ⟨a,ha⟩ := hs (ofAdd t)
    have he : f.val (q a).toAdd = g.val (q a).toAdd := congrFun (congrArg Subtype.val h) a
    rw [ha] at he
    exact he
  · intro f
    choose s h using hs
    let b : BiquadFour → P := fun g => f.val (s (ofAdd g))
    have hb (x : G) : f.val x = b (q x).toAdd :=
      biquad_picard_fiber D q f x _ (h _).symm
    have h0 : b 0 = 0 := by
      have hf := f.property.2 1 1
      rw [one_mul,map_one,show (1 : Multiplicative BiquadFour).toAdd = 0 from rfl,
        biquad_action_zero] at hf
      have hz := hb 1
      rw [map_one] at hz
      exact hz.symm.trans (add_left_cancel (hf.symm.trans (add_zero _).symm))
    refine ⟨⟨b,h0,fun g k => ?_⟩,Subtype.ext (funext (fun x => (hb x).symm))⟩
    have he := f.property.2 (s (ofAdd g)) (s (ofAdd k))
    rw [hb (_*_ ),map_mul,h,h] at he
    exact he

noncomputable def biquadDescent (hs : Function.Surjective q) (hq : IsLocallyConstant q) :
    Quotient (biquadPicardClasses D) ≃ Quotient (biquadContinuousClasses D q) := by
  let e := Equiv.ofBijective (biquadPull D q hq) (biquad_pull_bijective D q hq hs)
  refine Quotient.congr e (fun f g => ?_)
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,fun x => hp (q x).toAdd⟩
  · rintro ⟨p,hp⟩
    refine ⟨p,fun t => ?_⟩
    obtain ⟨a,ha⟩ := hs (ofAdd t)
    have he : f.val (q a).toAdd - g.val (q a).toAdd = D.act (q a).toAdd p - p := hp a
    rw [ha] at he
    exact he

end Manin
