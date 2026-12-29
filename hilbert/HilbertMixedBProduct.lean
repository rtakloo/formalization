import HilbertMixedExceptionalProduct
import HilbertMixedIdentityScalar

/-! §24. Identify the two B products from their defining torus integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedBProduct (weyl : Bool) : ℂ :=
  ∏ w : E, ∫ y, mixedOriginal w.val (L w.val w.property)
    (mixedMatrix y⁻¹ (if weyl then some 0 else none) 0) ∂(L w.val w.property).P.ν

theorem mixed_b_product (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (D : ∀ w hw, MixedFamily w (L w hw)) (weyl : Bool) :
    mixedBProduct E τ L weyl = mixedExceptionalSpectral E τ L D weyl := by
  unfold mixedBProduct mixedExceptionalSpectral
  apply prod_congr rfl
  intro w _
  let N := L w.val w.property
  let A := D w.val w.property
  have hc := hexc w.val w.property
  cases weyl
  · simp only [Bool.false_eq_true,if_false]
    obtain ⟨_,hb,ha⟩ := mixed_identity_scalar w.val N hc
    exact hb.trans ha
  · simp only [if_true]
    exact (mixed_weyl_scalar w.val N A.family A.unram hc).2.2

end QuadraticTwists.Hilbert.Hecke
