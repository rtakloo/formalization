import Manin.BiquadDescent
import Manin.BiquadPicard
import Manin.BiquadLocalization

/-! Example 9.3. Continuous classes killed by the boundary permutation
map are inflated from the four-group. Local constancy of the correcting
cochain follows from injectivity on normalized lattice vectors. -/
namespace Manin
open Multiplicative

variable {S P G : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P) [Group G] [TopologicalSpace G]
    (q : G →* Multiplicative BiquadFour)

theorem biquad_continuous_difference {i j : G → S → ℤ}
    (hi : IsLocallyConstant i) (hj : IsLocallyConstant j)
    (hi1 : i 1 = 0) (hj1 : j 1 = 0) (he : ∀ g, D.π (i g) = D.π (j g)) :
    ∃ b : G → BiquadFour → ℤ, IsLocallyConstant b ∧ b 1 = 0 ∧
      (∀ g, b g 0 = 0) ∧ ∀ g s, D.L s (b g) = i g s - j g s := by
  have hz (g : G) : D.π (i g - j g) = 0 := by rw [map_sub,he,sub_self]
  choose b hb hL using fun g => (D.zero _).mp (hz g)
  refine ⟨b,?_,?_,hb,hL⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact ((hi.eventually_eq g).and (hj.eventually_eq g)).mono fun h hh =>
      D.inj _ _ (hb h) (hb g) fun s => by rw [hL,hL,hh.1,hh.2]
  · apply D.inj _ _ (hb 1) rfl
    intro s
    rw [hL,hi1,hj1,sub_self,Pi.zero_apply,map_zero]

omit [TopologicalSpace G] in
theorem biquad_continuous_compare {z w : G → G → BiquadFour → ℤ}
    (hz : ∀ g h, z g h 0 = 0) (hw : ∀ g h, w g h 0 = 0)
    {i j : G → S → ℤ}
    (hi : ∀ g h s, D.L s (z g h) = i g s + i h ((q g)⁻¹ • s) - i (g*h) s)
    (hj : ∀ g h s, D.L s (w g h) = j g s + j h ((q g)⁻¹ • s) - j (g*h) s)
    {b : G → BiquadFour → ℤ} (hb : ∀ g, b g 0 = 0)
    (hL : ∀ g s, D.L s (b g) = i g s - j g s) (g h : G) :
    z g h - w g h = b g + biquadTranslate (q g) (b h) - b (g*h) := by
  change z g h - w g h = b g + (fun x => b h (x+(q g).toAdd) - b h (q g).toAdd)
    - b (g*h)
  apply D.inj
  · simp only [Pi.sub_apply,hz,hw,sub_self]
  · simp only [Pi.sub_apply,Pi.add_apply,hb,zero_add,sub_self,add_zero]
  intro s
  rw [map_sub,map_sub,map_add,D.equiv s (q g).toAdd (b h) (hb h),hi,hj,hL,hL,hL]
  change i g s + i h ((q g)⁻¹ • s) - i (g*h) s -
    (j g s + j h ((q g)⁻¹ • s) - j (g*h) s) =
    (i g s - j g s) + (i h ((q g)⁻¹ • s) - j h ((q g)⁻¹ • s)) -
    (i (g*h) s - j (g*h) s)
  abel

variable [CompactSpace G] [NoZeroSMulDivisors ℤ P]

theorem biquad_continuous_split (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    {z : G → G → BiquadFour → ℤ} (hn : ∀ g h, z g h 0 = 0)
    (hi : ∃ i : G → S → ℤ, IsLocallyConstant i ∧ i 1 = 0 ∧
      ∀ g h s, D.L s (z g h) = i g s + i h ((q g)⁻¹ • s) - i (g*h) s) :
    ∃ c : BiquadIntegralTwo, ∃ b : G → BiquadFour → ℤ, IsLocallyConstant b ∧
      b 1 = 0 ∧ (∀ g, b g 0 = 0) ∧ ∀ g h,
      z g h - c.val (q g).toAdd (q h).toAdd =
        b g + biquadTranslate (q g) (b h) - b (g*h) := by
  obtain ⟨i,hi,hi1,hd⟩ := hi
  have hcross (g h : G) : D.π (i (g*h)) = D.π (i g) + D.act (q g).toAdd (D.π (i h)) := by
    have hv : D.π (i g + (fun s => i h ((ofAdd (q g).toAdd)⁻¹ • s)) - i (g*h)) = 0 :=
      (D.zero _).mpr ⟨z g h,hn g h,hd g h⟩
    rw [map_sub,map_add,D.map] at hv
    exact (sub_eq_zero.mp hv).symm
  let F : BiquadContinuousCrossed D q := ⟨fun g => D.π (i g),hi.comp D.π,hcross⟩
  obtain ⟨f,hf⟩ := (biquad_pull_bijective D q hq hs).2 F
  obtain ⟨c,j,hj0,hπ,hc⟩ := biquad_picard_lift D f
  let k := fun g => j (q g).toAdd
  have hk : IsLocallyConstant k := hq.comp (fun a => j a.toAdd)
  have hk1 : k 1 = 0 := by
    dsimp only [k]
    rw [map_one]
    exact hj0
  have he (g : G) : D.π (i g) = D.π (k g) := by
    dsimp only [k]
    rw [hπ]
    exact congrFun (congrArg Subtype.val hf.symm) g
  obtain ⟨b,hb,hb1,hb0,hL⟩ := biquad_continuous_difference D hi hk hi1 hk1 he
  refine ⟨c,b,hb,hb1,hb0,?_⟩
  refine biquad_continuous_compare D q (w := fun g h => c.val (q g).toAdd (q h).toAdd)
    (j := k) hn (fun g h => c.property.2.2.1 (q g).toAdd (q h).toAdd) hd ?_ hb0 hL
  intro g h s
  dsimp only [k]
  rw [map_mul]
  exact hc (q g).toAdd (q h).toAdd s

end Manin
