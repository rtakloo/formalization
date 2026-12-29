import HilbertMixedSignIntegral
import HilbertLocalWeights

/-! §24, lines 5385–5395. The positive global root number part
of the actual Plancherel product, with the archimedean sign once. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

variable (D : ∀ w hw, MixedFamily w (L w hw)) (n : InfinitePlace F → ℕ)

def mixedPositiveWeight (σ : ∀ w : E, (L w.val w.property).D.Ω) : ℂ :=
  if mixedInfinitySign n *
      (∏ w : E, (labelSign ((D w.val w.property).label (σ w)).2:ℂ)) = 1 then
    ∏ w : E, ((L w.val w.property).B.A (σ w):ℂ)
  else 0

theorem mixed_positive_sign (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (he : ∀ j, Even (n j+1)) :
    Integrable (mixedPositiveWeight E τ L D n) (Measure.pi fun w : E => (L w.val w.property).pl) ∧
    mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) =
      2 * ∫ σ, mixedPositiveWeight E τ L D n σ ∂Measure.pi (fun w : E => (L w.val w.property).pl) := by
  let μ := fun w : E => (L w.val w.property).pl
  letI : ∀ w : E, SigmaFinite (μ w) := fun w =>
    mixed_plancherel_sigma w.val (L w.val w.property) (D w.val w.property) (hexc w.val w.property)
  let A := fun (w : E) (x : (L w.val w.property).D.Ω) => ((L w.val w.property).B.A x:ℂ)
  let e := fun (w : E) (x : (L w.val w.property).D.Ω) =>
    (labelSign ((D w.val w.property).label x).2:ℂ)
  have hs (w : E) (x : (L w.val w.property).D.Ω) : (e w x)^2 = 1 := by
    unfold e
    rw [← Complex.ofReal_pow,label_sign_square,Complex.ofReal_one]
  have hi (w : E) := mixed_weight_integrable w.val (L w.val w.property)
    (D w.val w.property) (hexc w.val w.property)
  rw [mixedBPlus,mixed_b_product E τ L hexc D false,mixed_b_product E τ L hexc D true]
  exact mixed_sign_integral μ A e (mixedInfinitySign n) (mixed_infinity_sq n he)
    hs (fun w => hi w false) (fun w => hi w true)

end QuadraticTwists.Hilbert.Hecke
