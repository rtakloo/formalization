import Manin.BiquadSigns
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

/-! Example 9.3. The image of the Galois group of a normal overfield
in the two sign coordinates. Restriction to the radical subfield is
continuous and surjective. Its kernel is exactly the common sign kernel. -/
namespace Manin
open IntermediateField
open scoped Classical

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : F} {x y : E}

theorem biquad_restrict_sign (L : IntermediateField F E) [Normal F L]
    (X : L) (σ : E ≃ₐ[F] E) :
    biquadSign X (AlgEquiv.restrictNormalHom L σ) = biquadSign X.val σ := by
  have h : AlgEquiv.restrictNormalHom L σ X = X ↔ σ X.val = X.val := by
    rw [← (algebraMap L E).injective.eq_iff]
    change algebraMap L E (σ.restrictNormal L X) = algebraMap L E X ↔ _
    rw [AlgEquiv.restrictNormal_commutes]
    rfl
  simp only [biquadSign,h]

noncomputable def biquadImage (hx : x ^ 2 = algebraMap F E a)
    (hy : y ^ 2 = algebraMap F E b) : AddSubgroup BiquadFour :=
  (biquadSigns hx hy).range.toAddSubgroup'

theorem biquad_image_mem (hx : x ^ 2 = algebraMap F E a)
    (hy : y ^ 2 = algebraMap F E b) (t : BiquadFour) :
    t ∈ biquadImage hx hy ↔ ∃ g, (biquadSigns hx hy g).toAdd = t := Iff.rfl

theorem biquad_image_card [CharZero F] [IsGalois F E]
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b) :
    IsLocallyConstant (biquadSigns hx hy) ∧
    Nat.card (biquadImage hx hy) = Module.finrank F (adjoin F {x,y}) := by
  let L := adjoin F {x,y}
  letI : FiniteDimensional F L := Module.finite_of_finrank_pos (biquad_degree_positive hx hy)
  letI : IsGalois F L := biquad_galois hx hy
  let X : L := ⟨x,subset_adjoin F {x,y} (by simp)⟩
  let Y : L := ⟨y,subset_adjoin F {x,y} (by simp)⟩
  have hX : X ^ 2 = algebraMap F L a := by apply Subtype.ext; exact hx
  have hY : Y ^ 2 = algebraMap F L b := by apply Subtype.ext; exact hy
  let f := biquadSigns hX hY
  have hi : Function.Injective f := biquad_signs_injective (x := x) (y := y) rfl hX hY rfl rfl
  let r : (E ≃ₐ[F] E) →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective E
  have he (σ : E ≃ₐ[F] E) : f (r σ) = biquadSigns hx hy σ :=
    congrArg Multiplicative.ofAdd (Prod.ext (biquad_restrict_sign L X σ)
      (biquad_restrict_sign L Y σ))
  constructor
  · have h : IsLocallyConstant r :=
      (IsLocallyConstant.iff_continuous r).mpr (InfiniteGalois.restrictNormalHom_continuous L)
    rw [show ⇑(biquadSigns hx hy) = f ∘ r from funext (fun σ => (he σ).symm)]
    exact h.comp f
  · have heq : (biquadSigns hx hy).range = f.range := by
      ext t
      constructor
      · rintro ⟨σ,rfl⟩
        exact ⟨r σ,he σ⟩
      · rintro ⟨τ,rfl⟩
        obtain ⟨σ,rfl⟩ := hr τ
        exact ⟨σ,(he σ).symm⟩
    change Nat.card (biquadSigns hx hy).range = _
    rw [heq,← biquad_aut_card hx hy]
    exact (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm

end Manin
