import Manin.BiquadPermutation
import Manin.BiquadHOneLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Example 9.3. An integral two-cocycle in a permutation module
splits if each diagonal stabilizer value is even. Here each group
element has order dividing two. -/
namespace Manin
open Multiplicative

variable {S : Type*} [MulAction (Multiplicative BiquadFour) S]
    {F : BiquadFour → BiquadFour → S → ℤ}

theorem biquad_boundary_average
    (hF : ∀ g h k s, F g h s + F (g+h) k s =
      F h k ((ofAdd g)⁻¹ • s) + F g (h+k) s) (h0 : ∀ h s, F 0 h s = 0) :
    ∃ z : BiquadFour → S → ℚ, (∀ s, z 0 s = 0) ∧
      ∀ g h s, z g s + z h ((ofAdd g)⁻¹ • s) - z (g+h) s = (F g h s : ℚ) := by
  let z := fun g s => (∑ k : BiquadFour, (F g k s : ℚ)) / 4
  refine ⟨z,by simp [z,h0],fun g h s => ?_⟩
  have hp (k : BiquadFour) : (F g h s : ℚ) + F (g+h) k s =
      (F h k ((ofAdd g)⁻¹ • s) : ℚ) + F g (h+k) s := by
    exact_mod_cast hF g h k s
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset BiquadFour) = Finset.univ)
    (fun k _ => hp k)
  have ht : (∑ k : BiquadFour, (F g (h+k) s : ℚ)) = ∑ k : BiquadFour, (F g k s : ℚ) :=
    Equiv.sum_comp (Equiv.addLeft h) (fun k => (F g k s : ℚ))
  have hcard : Fintype.card BiquadFour = 4 := by
    change Fintype.card (ZMod 2 × ZMod 2) = 4
    rw [Fintype.card_prod,ZMod.card]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,
    nsmul_eq_mul,ht] at hs
  dsimp only [z]
  norm_num at hs
  linarith only [hs]

theorem biquad_boundary_lift {z : BiquadFour → S → ℚ} (hz : ∀ s, z 0 s = 0)
    (hd : ∀ g h s, z g s + z h ((ofAdd g)⁻¹ • s) - z (g+h) s = (F g h s : ℚ))
    (heven : ∀ g s, ofAdd g • s = s → ∃ n : ℤ, F g g s = n+n) :
    ∃ i : BiquadFour → S → ℤ, (∀ s, i 0 s = 0) ∧
      ∀ g h s, F g h s = i g s + i h ((ofAdd g)⁻¹ • s) - i (g+h) s := by
  let f := fun (g : Multiplicative BiquadFour) (s : S) => (z g.toAdd s : BiquadCircle)
  have hf : ∀ g h s, f (g*h) s = f g s + f h (g⁻¹ • s) := by
    intro g h s
    have he : ((z g.toAdd s + z h.toAdd (g⁻¹ • s) - z (g.toAdd+h.toAdd) s : ℚ) :
        BiquadCircle) = 0 := by
      apply (biquad_integral_iff _).mpr
      exact ⟨F g.toAdd h.toAdd s,(hd g.toAdd h.toAdd s).symm⟩
    rw [AddCircle.coe_sub,AddCircle.coe_add] at he
    exact (sub_eq_zero.mp he).symm
  have hfix (g : Multiplicative BiquadFour) (s : S) (hg : g • s = s) : f g s = 0 := by
    obtain ⟨n,hn⟩ := heven g.toAdd s hg
    have ht : ∀ t : BiquadFour, t+t = 0 := by decide
    have hi : (ofAdd g.toAdd)⁻¹ • s = s := inv_smul_eq_iff.mpr hg.symm
    have h := hd g.toAdd g.toAdd s
    rw [ht,hz,hi,hn,Int.cast_add] at h
    exact (biquad_integral_iff (z g.toAdd s)).mpr ⟨n,by linarith only [h]⟩
  obtain ⟨b,hb⟩ := (biquad_permutation_iff hf).mpr hfix
  choose v hv _ using fun s => biquad_circle_lift (b s)
  have hi (g : BiquadFour) (s : S) :
      ∃ n : ℤ, (n : ℚ) = z g s - (v ((ofAdd g)⁻¹ • s) - v s) := by
    apply (biquad_integral_iff _).mp
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hv,hv]
    exact sub_eq_zero.mpr (hb (ofAdd g) s)
  choose i hi using hi
  refine ⟨i,fun s => ?_,fun g h s => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [hi,hz,show ofAdd (0 : BiquadFour) = 1 from rfl,inv_one,one_smul,
      sub_self,sub_self,Int.cast_zero]
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sub,Int.cast_add,hi,hi,hi,← hd,
      show ofAdd (g+h) = ofAdd g * ofAdd h from rfl,mul_inv_rev,mul_smul]
    abel

end Manin
