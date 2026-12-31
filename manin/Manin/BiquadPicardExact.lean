import Manin.BiquadPicardLift

/-! Exactness of the connecting map on lifted cochains. The reverse
implication uses vanishing of integral permutation one-cohomology. -/
namespace Manin
open Multiplicative

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

theorem biquad_picard_exact {i : BiquadFour → S → ℤ} (hi : i 0 = 0)
    {c : BiquadFour → BiquadFour → BiquadFour → ℤ} (hn : ∀ g h, c g h 0 = 0)
    (hd : ∀ g h s, D.L s (c g h) = i g s + i h ((ofAdd g)⁻¹ • s) - i (g+h) s) :
    (∃ p : P, ∀ g, D.π (i g) = D.act g p - p) ↔ BiquadIntegralBoundary ⊤ c := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,rfl⟩ := D.onto p
    have hz (g : BiquadFour) : D.π (i g - ((fun s => w ((ofAdd g)⁻¹ • s)) - w)) = 0 := by
      rw [map_sub,map_sub,D.map,hp,sub_self]
    choose b hb he using fun g => (D.zero _).mp (hz g)
    have hb0 : b 0 = 0 := by
      apply D.inj _ _ (hb 0) rfl
      intro s
      simp only [he,hi,Pi.sub_apply,Pi.zero_apply,show ofAdd (0 : BiquadFour) = 1 from rfl,
        inv_one,one_smul,sub_self,map_zero]
    refine ⟨b,fun x => congrFun hb0 x,hb,fun g _ h _ => ?_⟩
    have hv : c g h = b g + (fun x => b h (x+g) - b h g) - b (g+h) := by
      apply D.inj _ _ (hn g h)
      · simp only [Pi.sub_apply,Pi.add_apply,hb,zero_add,sub_self,add_zero]
      intro s
      rw [map_sub,map_add,D.equiv s g (b h) (hb h)]
      simp only [hd,he,Pi.sub_apply,show ofAdd (g+h) = ofAdd g * ofAdd h from rfl,
        mul_inv_rev,mul_smul]
      abel
    exact fun x => congrFun hv x
  · rintro ⟨b,_,hb,he⟩
    let z := fun (g : Multiplicative BiquadFour) s => i g.toAdd s - D.L s (b g.toAdd)
    have hz (g h : Multiplicative BiquadFour) (s : S) :
        z (g*h) s = z g s + z h (g⁻¹ • s) := by
      have hv : c g.toAdd h.toAdd = b g.toAdd +
          (fun x => b h.toAdd (x+g.toAdd) - b h.toAdd g.toAdd) - b (g.toAdd+h.toAdd) :=
        funext (he _ (AddSubgroup.mem_top _) _ (AddSubgroup.mem_top _))
      have hh := hd g.toAdd h.toAdd s
      rw [hv,map_sub,map_add,D.equiv s g.toAdd (b h.toAdd) (hb h.toAdd)] at hh
      change i (g.toAdd+h.toAdd) s - D.L s (b (g.toAdd+h.toAdd)) =
        (i g.toAdd s - D.L s (b g.toAdd)) +
        (i h.toAdd ((ofAdd g.toAdd)⁻¹ • s) - D.L ((ofAdd g.toAdd)⁻¹ • s) (b h.toAdd))
      linarith only [hh]
    obtain ⟨w,hw⟩ := biquad_permutation_split hz
    refine ⟨D.π w,fun g => ?_⟩
    have hπ : D.π (fun s => D.L s (b g)) = 0 :=
      (D.zero _).mpr ⟨b g,hb g,fun _ => rfl⟩
    have hv : i g - (fun s => D.L s (b g)) = (fun s => w ((ofAdd g)⁻¹ • s)) - w :=
      funext (hw (ofAdd g))
    have h := congrArg D.π hv
    rw [map_sub,map_sub,hπ,sub_zero,D.map] at h
    exact h

theorem biquad_picard_iff {f k : BiquadPicardCrossed D} {c d : BiquadIntegralTwo}
    (hf : BiquadPicardLifts D f c) (hk : BiquadPicardLifts D k d) :
    (biquadPicardClasses D).r f k ↔ biquadHTwoClasses.r c d := by
  obtain ⟨i,hi,hπ,hd⟩ := hf
  obtain ⟨j,hj,hπ',hd'⟩ := hk
  rw [biquad_h_two_classes]
  have he : ∀ g h s, D.L s ((c.val-d.val) g h) =
      (i-j) g s + (i-j) h ((ofAdd g)⁻¹ • s) - (i-j) (g+h) s := by
    intro g h s
    simp only [Pi.sub_apply,map_sub,hd,hd']
    abel
  have hn : ∀ g h, (c.val-d.val) g h 0 = 0 := by
    simp only [Pi.sub_apply,c.property.2.2.1,d.property.2.2.1,sub_self,implies_true]
  rw [← biquad_picard_exact D (i := i-j) (by simp [hi,hj]) hn he]
  change (∃ p : P, ∀ g, f.val g - k.val g = D.act g p - p) ↔ _
  simp only [Pi.sub_apply,map_sub,hπ,hπ']

end Manin
