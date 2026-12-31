import Manin.BiquadSequence

/-! Example 9.3. Lift a Picard cocycle to the boundary lattice. Its
coboundary comes from a unique normalized lattice two-cocycle. -/
namespace Manin
open Multiplicative

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

def BiquadPicardLifts (f : BiquadPicardCrossed D) (c : BiquadIntegralTwo) : Prop :=
  ∃ i : BiquadFour → S → ℤ, i 0 = 0 ∧ (∀ g, D.π (i g) = f.val g) ∧
    ∀ g h s, D.L s (c.val g h) = i g s + i h ((ofAdd g)⁻¹ • s) - i (g+h) s

theorem biquad_picard_normal {i : BiquadFour → S → ℤ} (hi : i 0 = 0)
    {c : BiquadFour → BiquadFour → BiquadFour → ℤ} (hn : ∀ g h, c g h 0 = 0)
    (hd : ∀ g h s, D.L s (c g h) = i g s + i h ((ofAdd g)⁻¹ • s) - i (g+h) s) :
    BiquadTwo c := by
  refine ⟨fun h => ?_,fun g => ?_,hn,fun g h k => ?_⟩
  · have he : c 0 h = 0 := by
      apply D.inj _ _ (hn 0 h) rfl
      intro s
      simp only [hd,hi,zero_add,show ofAdd (0 : BiquadFour) = 1 from rfl,inv_one,one_smul,
        Pi.zero_apply,sub_self,map_zero]
    exact fun x => congrFun he x
  · have he : c g 0 = 0 := by
      apply D.inj _ _ (hn g 0) rfl
      intro s
      simp only [hd,hi,add_zero,Pi.zero_apply,sub_self,map_zero]
    exact fun x => congrFun he x
  · have he : c g h + c (g+h) k =
        (fun x => c h k (x+g) - c h k g) + c g (h+k) := by
      apply D.inj
      · simp only [Pi.add_apply,hn,add_zero]
      · simp only [Pi.add_apply,zero_add,sub_self,hn,add_zero]
      intro s
      rw [map_add,map_add,D.equiv s g (c h k) (hn h k)]
      simp only [hd,show ofAdd (g+h) = ofAdd g * ofAdd h from rfl,mul_inv_rev,
        mul_smul,add_assoc]
      abel
    exact fun x => congrFun he x

theorem biquad_picard_lift (f : BiquadPicardCrossed D) :
    ∃ c : BiquadIntegralTwo, BiquadPicardLifts D f c := by
  choose j hj using fun g => D.onto (f.val g)
  let i := fun g => if g = (0 : BiquadFour) then (0 : S → ℤ) else j g
  have hi : i 0 = 0 := if_pos rfl
  have hπ (g) : D.π (i g) = f.val g := by
    by_cases h : g = 0
    · rw [h,hi,map_zero,f.property.1]
    · exact (congrArg D.π (if_neg h : i g = j g)).trans (hj g)
  have hz (g h : BiquadFour) :
      D.π (i g + (fun s => i h ((ofAdd g)⁻¹ • s)) - i (g+h)) = 0 := by
    rw [map_sub,map_add,D.map,hπ,hπ,hπ,f.property.2,sub_self]
  choose c hn hd using fun g h => (D.zero _).mp (hz g h)
  exact ⟨⟨c,biquad_picard_normal D hi hn hd⟩,i,hi,hπ,hd⟩

theorem biquad_picard_preimage (c : BiquadIntegralTwo) :
    ∃ f : BiquadPicardCrossed D, BiquadPicardLifts D f c := by
  obtain ⟨i,hi,hd⟩ := biquad_boundary_split D.L D.equiv c
  have hi0 : i 0 = 0 := funext hi
  have hf (g h : BiquadFour) : D.π (i (g+h)) = D.π (i g) + D.act g (D.π (i h)) := by
    have hz : D.π (i g + (fun s => i h ((ofAdd g)⁻¹ • s)) - i (g+h)) = 0 :=
      (D.zero _).mpr ⟨c.val g h,c.property.2.2.1 g h,hd g h⟩
    rw [map_sub,map_add,D.map] at hz
    exact (sub_eq_zero.mp hz).symm
  exact ⟨⟨fun g => D.π (i g),by simp [hi0],hf⟩,i,hi0,fun _ => rfl,hd⟩

end Manin
