import Manin.BiquadLocalization
import Manin.BiquadSequence

/-! Example 9.3. A normalized continuous cochain model of degree two
for the character lattice over the absolute Galois group. -/
namespace Manin
open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]
    (q : G →* Multiplicative BiquadFour)

def BiquadGaloisCocycle (z : G → G → BiquadFour → ℤ) : Prop :=
  IsLocallyConstant (fun p : G × G => z p.1 p.2) ∧
  (∀ h, z 1 h = 0) ∧ (∀ g, z g 1 = 0) ∧ (∀ g h, z g h 0 = 0) ∧
  ∀ g h k, z g h + z (g*h) k = biquadTranslate (q g) (z h k) + z g (h*k)

abbrev BiquadGaloisTwo := {z // BiquadGaloisCocycle q z}

noncomputable def biquadGaloisClasses : Setoid (BiquadGaloisTwo q) where
  r z w := ∃ b : G → BiquadFour → ℤ, IsLocallyConstant b ∧ b 1 = 0 ∧ (∀ g, b g 0 = 0) ∧
    ∀ g h, z.val g h - w.val g h = b g + biquadTranslate (q g) (b h) - b (g*h)
  iseqv := by
    constructor
    · intro z
      exact ⟨fun _ => 0, IsLocallyConstant.const _,rfl,fun _ => rfl,fun g h => by simp⟩
    · rintro z w ⟨b,hb,h1,h0,hd⟩
      refine ⟨fun x => -b x,hb.comp Neg.neg,by simp [h1],fun g => by simp [h0],fun g h => ?_⟩
      simp only [map_neg]
      rw [← neg_sub (z.val g h) (w.val g h),hd]
      abel
    · rintro z w y ⟨b,hb,h1,h0,hd⟩ ⟨u,hu,hu1,hu0,he⟩
      refine ⟨fun x => b x + u x,hb.comp₂ hu (· + ·),by simp [h1,hu1],
        fun g => by simp [h0,hu0],fun g h => ?_⟩
      simp only [map_add]
      rw [← sub_add_sub_cancel (z.val g h) (w.val g h) (y.val g h),hd,he]
      abel

noncomputable def biquadInflatedTwo (hq : IsLocallyConstant q) (c : BiquadIntegralTwo) :
    BiquadGaloisTwo q := by
  refine ⟨fun g h => c.val (q g).toAdd (q h).toAdd,?_,?_,?_,?_,?_⟩
  · exact (hq.comp_continuous continuous_fst).comp₂ (hq.comp_continuous continuous_snd)
      (fun a b => c.val a.toAdd b.toAdd)
  · intro h
    simp only [map_one]
    exact funext (c.property.1 _)
  · intro g
    simp only [map_one]
    exact funext (c.property.2.1 _)
  · exact fun g h => c.property.2.2.1 _ _
  · intro g h k
    simp only [map_mul]
    exact funext (c.property.2.2.2 (q g).toAdd (q h).toAdd (q k).toAdd)

variable (hq : IsLocallyConstant q)

theorem biquad_inflated_respects {c d : BiquadIntegralTwo} (he : biquadHTwoClasses.r c d) :
    (biquadGaloisClasses q).r (biquadInflatedTwo q hq c) (biquadInflatedTwo q hq d) := by
  obtain ⟨b,h1,h0,hb⟩ := (biquad_h_two_classes c d).mp he
  refine ⟨fun g => b (q g).toAdd,hq.comp (fun a => b a.toAdd),?_,fun _ => h0 _,?_⟩
  · simp only [map_one]
    exact funext h1
  · intro g h
    simp only [map_mul]
    exact funext (hb (q g).toAdd (AddSubgroup.mem_top _) (q h).toAdd (AddSubgroup.mem_top _))

noncomputable def biquadInflation : Quotient biquadHTwoClasses → Quotient (biquadGaloisClasses q) :=
  Quotient.lift (fun c => Quotient.mk (biquadGaloisClasses q) (biquadInflatedTwo q hq c))
    (fun _ _ h => Quotient.sound (biquad_inflated_respects q hq h))

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

def biquadGaloisKernel : Set (Quotient (biquadGaloisClasses q)) :=
  {a | ∃ z : BiquadGaloisTwo q, Quotient.mk (biquadGaloisClasses q) z = a ∧
    ∃ i : G → S → ℤ, IsLocallyConstant i ∧ i 1 = 0 ∧
      ∀ g h s, D.L s (z.val g h) = i g s + i h ((q g)⁻¹ • s) - i (g*h) s}

theorem biquad_inflation_mem (a : Quotient biquadHTwoClasses) :
    biquadInflation q hq a ∈ biquadGaloisKernel q D := by
  refine Quotient.inductionOn a fun c => ?_
  obtain ⟨i,h1,hi⟩ := biquad_boundary_split D.L D.equiv c
  refine ⟨biquadInflatedTwo q hq c,rfl,fun g => i (q g).toAdd,
    hq.comp (fun a => i a.toAdd),?_,fun g h s => ?_⟩
  · simp only [map_one]
    exact funext h1
  · simp only [map_mul]
    exact hi (q g).toAdd (q h).toAdd s

end Manin
