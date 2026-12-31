import Manin.BiquadDegree
import Manin.BiquadClasses
import Mathlib.SetTheory.Cardinal.Finite

/-! Example 9.3. Restriction to the two square roots embeds the
automorphism group into the two independent sign changes. -/
namespace Manin
open IntermediateField
open scoped Classical

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : F} {x y : E}

noncomputable def biquadSign (x : E) (σ : E ≃ₐ[F] E) : ZMod 2 :=
  if σ x = x then 0 else 1

theorem biquad_sign_cases (hx : x ^ 2 = algebraMap F E a) (σ : E ≃ₐ[F] E) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hx, σ.commutes]

theorem biquad_sign_add (hx : x ^ 2 = algebraMap F E a) (σ τ : E ≃ₐ[F] E) :
    biquadSign x (σ * τ) = biquadSign x σ + biquadSign x τ := by
  by_cases ht : τ x = x
  · simp [biquadSign,AlgEquiv.mul_apply,ht]
  have ht' := (biquad_sign_cases hx τ).resolve_left ht
  have hn : -x ≠ x := fun h => ht (ht'.trans h)
  by_cases hs : σ x = x
  · simp [biquadSign,AlgEquiv.mul_apply,ht',map_neg,hs,hn]
  have hs' := (biquad_sign_cases hx σ).resolve_left hs
  simp [biquadSign,AlgEquiv.mul_apply,ht',map_neg,hs',hn,show (1 : ZMod 2) + 1 = 0 by decide]

theorem biquad_sign_injective (hx : x ^ 2 = algebraMap F E a)
    {σ τ : E ≃ₐ[F] E} (h : biquadSign x σ = biquadSign x τ) : σ x = τ x := by
  by_cases hs : σ x = x <;> by_cases ht : τ x = x
  · exact hs.trans ht.symm
  · simp [biquadSign,hs,ht] at h
  · simp [biquadSign,hs,ht] at h
  · exact ((biquad_sign_cases hx σ).resolve_left hs).trans
      ((biquad_sign_cases hx τ).resolve_left ht).symm

noncomputable def biquadSigns (hx : x ^ 2 = algebraMap F E a)
    (hy : y ^ 2 = algebraMap F E b) : (E ≃ₐ[F] E) →* Multiplicative BiquadFour where
  toFun σ := Multiplicative.ofAdd (biquadSign x σ,biquadSign y σ)
  map_one' := by
    change (biquadSign x (1 : E ≃ₐ[F] E),biquadSign y (1 : E ≃ₐ[F] E)) = ((0,0) : BiquadFour)
    simp [biquadSign]
  map_mul' σ τ := congrArg Multiplicative.ofAdd
    (Prod.ext (biquad_sign_add hx σ τ) (biquad_sign_add hy σ τ))

theorem biquad_signs_injective {L : IntermediateField F E}
    (hL : L = adjoin F {x,y}) {X Y : L} (hX : X ^ 2 = algebraMap F L a)
    (hY : Y ^ 2 = algebraMap F L b) (hx : X.val = x) (hy : Y.val = y) :
    Function.Injective (biquadSigns hX hY) := by
  subst L
  intro σ τ he
  have hs := congrArg Multiplicative.toAdd he
  have h₁ : σ X = τ X := biquad_sign_injective hX (congrArg Prod.fst hs)
  have h₂ : σ Y = τ Y := biquad_sign_injective hY (congrArg Prod.snd hs)
  rw [show X = ⟨x,subset_adjoin F {x,y} (by simp)⟩ from Subtype.ext hx] at h₁
  rw [show Y = ⟨y,subset_adjoin F {x,y} (by simp)⟩ from Subtype.ext hy] at h₂
  have heq : σ.toAlgHom = τ.toAlgHom := by
    apply adjoin_algHom_ext
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz|hz
    · subst z; exact h₁
    · have hzy := Set.mem_singleton_iff.mp hz
      subst z
      exact h₂
  exact AlgEquiv.ext (fun z => DFunLike.congr_fun heq z)

theorem biquad_sign_equiv [CharZero F]
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b)
    (hd : Module.finrank F (adjoin F {x,y}) = 4) :
    ∃ e : (adjoin F {x,y} ≃ₐ[F] adjoin F {x,y}) ≃* Multiplicative BiquadFour,
      ∀ σ, (e σ).toAdd =
        (biquadSign (⟨x,subset_adjoin F {x,y} (by simp)⟩ : adjoin F {x,y}) σ,
          biquadSign (⟨y,subset_adjoin F {x,y} (by simp)⟩ : adjoin F {x,y}) σ) := by
  let L := adjoin F {x,y}
  let X : L := ⟨x,subset_adjoin F {x,y} (by simp)⟩
  let Y : L := ⟨y,subset_adjoin F {x,y} (by simp)⟩
  have hX : X ^ 2 = algebraMap F L a := by apply Subtype.ext; exact hx
  have hY : Y ^ 2 = algebraMap F L b := by apply Subtype.ext; exact hy
  let f := biquadSigns hX hY
  have hi : Function.Injective f := biquad_signs_injective (x := x) (y := y) rfl hX hY rfl rfl
  have hc : Nat.card (L ≃ₐ[F] L) = Nat.card (Multiplicative BiquadFour) := by
    rw [biquad_aut_card hx hy,hd]
    change 4 = Nat.card BiquadFour
    simp [BiquadFour]
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩),fun _ => rfl⟩

end Manin
