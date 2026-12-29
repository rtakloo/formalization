import HilbertAxisRight
import HilbertAxisEquivariance

/-! §24. The Whittaker integral of an observable on the arithmetic
quotient. Its value at a(Δ) is exactly the WW integral. No local
factorization or normalization of the global scalar is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable (v : InfinitePlace F) (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

attribute [local instance] finiteGroupTop

def whittakerAxis (f : TraceQuotient F → ℂ) (g : TraceGroup F) : ℂ :=
  ∫ x in s, conj (ψ x) * f (leftProjection (diagonalPGL F).range (axisUnipotent x * g)) ∂μ

omit [Countable F] [μ.IsAddHaarMeasure] in
theorem whittakerAxis_delta (f : TraceQuotient F → ℂ) :
    whittakerAxis ψ μ s f (axisDelta E τ L) =
      ∫ x in s, conj (ψ x) * f (traceAxis E τ L x) ∂μ := by
  simp only [whittakerAxis,traceAxis,translatedAxis_factor]

omit [Countable F] [μ.IsAddHaarMeasure] in
theorem whittakerAxis_right (f : TraceQuotient F → ℂ) (g h : TraceGroup F) :
    whittakerAxis ψ μ s (f ∘ quotientRight (diagonalPGL F).range h) g =
      whittakerAxis ψ μ s f (g*h) := by
  simp only [whittakerAxis,Function.comp_apply,quotientRight_project,mul_assoc]

omit [Countable F] in
theorem traceAxis_to_group (g : TraceGroup F) (x : U) :
    quotientRight (diagonalPGL F).range ((axisDelta E τ L)⁻¹*g) (traceAxis E τ L x) =
      leftProjection (diagonalPGL F).range (axisUnipotent x*g) := by
  rw [traceAxis,quotientRight_project,translatedAxis_factor,mul_assoc,mul_inv_cancel_left]

include v L hc hbad hpψ productψ axis

theorem whittakerAxis_equivariant (f : TraceQuotient F → ℂ) (b : U) (g : TraceGroup F) :
    whittakerAxis ψ μ s f (axisUnipotent b * g) = ψ b * whittakerAxis ψ μ s f g := by
  simpa only [Function.comp_apply,traceAxis_to_group,axisUnipotent_add,mul_assoc,whittakerAxis]
    using twisted_axis_equivariance v E τ L hc hbad ψ hpψ productψ μ s axis
      (f ∘ quotientRight (diagonalPGL F).range ((axisDelta E τ L)⁻¹*g)) b

theorem whittakerAxis_integrable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)
    (f : TraceQuotient F → ℂ) (hf : Continuous f) (g : TraceGroup F) :
    Integrable (fun x => conj (ψ x) *
      f (leftProjection (diagonalPGL F).range (axisUnipotent x * g))) (μ.restrict s) := by
  have h : Continuous (quotientRight (diagonalPGL F).range ((axisDelta E τ L)⁻¹*g)) :=
    (quotientRight_joint (diagonalPGL F).range).comp (continuous_const.prodMk continuous_id)
  simpa only [Function.comp_apply,traceAxis_to_group] using
    twisted_axis_integrable v E τ L hc hbad ψ hpψ productψ μ s axis vol _ (hf.comp h)

end QuadraticTwists.Hilbert.Hecke
