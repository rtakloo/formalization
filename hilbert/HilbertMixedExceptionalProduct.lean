import HilbertMixedIdentityJoint
import HilbertMixedWeylFourier

/-! §§23 and 25. Exceptional factors of the two singular mixed terms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]

structure MixedFamily (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) where
  label : L.D.Ω → LocalLabel
  x : L.D.Ω → ℝ
  family : LocalFamily w L.D L.ψ L.P L.h L.H label x
  unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (family.table σ).table.b =
      (α+β) * (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ)⁻¹

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedExceptional (weyl : Bool) : ℂ :=
  ∏ w : E, ∫ p, (if weyl then mixedExcluded w.val (L w.val w.property) 0
    else mixedIdentityJoint w.val (L w.val w.property)) p
      ∂mixedMeasure w.val (L w.val w.property)

def mixedExceptionalSpectral (D : ∀ w hw, MixedFamily w (L w hw)) (weyl : Bool) : ℂ :=
  ∏ w : E, ∫ σ, (if weyl then (↑((L w.val w.property).B.A σ):ℂ) *
    (labelSign ((D w.val w.property).label σ).2:ℂ)
    else (↑((L w.val w.property).B.A σ):ℂ)) ∂(L w.val w.property).pl

theorem mixed_exceptional_product (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (D : ∀ w hw, MixedFamily w (L w hw)) (weyl : Bool) :
    mixedExceptional E τ L weyl =
      (∏ w : E, (Real.sqrt ((Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ)^d w.val):ℂ)) *
      (∏ w : E, (((1-(Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ)⁻¹)⁻¹:ℝ):ℂ)) *
      mixedExceptionalSpectral E τ L D weyl := by
  unfold mixedExceptional mixedExceptionalSpectral
  rw [mul_assoc,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  let N := L w.val w.property
  let A := D w.val w.property
  cases weyl
  · simp only [Bool.false_eq_true,if_false]
    have hi := (mixed_identity_joint w.val N (hexc w.val w.property)).2
    rw [(spectral_integrable N.D N.h N.pl N.H.unit N.hp N.B).2] at hi
    exact hi
  · simp only [if_true]
    exact (mixed_weyl_exceptional w.val N A.family A.unram (hexc w.val w.property)).2

end QuadraticTwists.Hilbert.Hecke
