import HilbertWhittakerAxis
import HilbertArithmeticRight
import HilbertContinuousReps
import HilbertTraceUnimodular

/-! §24. Continuous representatives of right translates, without
invariance of the original subspace. The Whittaker period uses
pointwise continuous values on the axis, never an L² class there. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar traceVolume_openPos
  adelicMeas adelicBorel trace_product_right

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "Ω" => traceVolume μ ν
local notation "U" => AdeleRing (𝓞 F) F

variable (V : Submodule ℂ (Lp ℂ 2 (traceVolume μ ν))) (h : ContinuousReps V)
    (v : V) (g : TraceGroup F)

theorem rightEvaluation_cont :
    Continuous (fun y => evaluation V h (quotientRight Λ g y) v) := by
  have hc : Continuous (quotientRight Λ g) :=
    (quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)
  exact (evaluation_cont V h v).comp hc

theorem rightEvaluation_ae :
    ⇑(traceRight μ ν g v.val) =ᵐ[Ω] (fun y => evaluation V h (quotientRight Λ g y) v) := by
  have hp : MeasurePreserving (quotientRight Λ g) Ω Ω :=
    quotientRight_preserving Λ (μ.prod (Measure.pi ν)) g
  filter_upwards [traceRight_ae μ ν g v.val,
    hp.quasiMeasurePreserving.ae (evaluation_ae V h v)] with y hy hz
  exact hy.trans hz

theorem rightEvaluation_unique {f : TraceQuotient F → ℂ} (hf : Continuous f)
    (he : ⇑(traceRight μ ν g v.val) =ᵐ[Ω] f) :
    f = (fun y => evaluation V h (quotientRight Λ g y) v) :=
  Measure.eq_of_ae_eq (he.symm.trans (rightEvaluation_ae μ ν V h v g)) hf
    (rightEvaluation_cont μ ν V h v g)

variable (ψ : AdeleRing (𝓞 F) F → ℂ) (m : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F))

theorem whittakerAxis_traceRight {f : TraceQuotient F → ℂ} (hf : Continuous f)
    (he : ⇑(traceRight μ ν g v.val) =ᵐ[Ω] f) :
    whittakerAxis ψ m s f 1 = whittakerAxis ψ m s (fun y => evaluation V h y v) g := by
  rw [rightEvaluation_unique μ ν V h v g hf he]
  simpa only [Function.comp_apply,one_mul] using
    whittakerAxis_right ψ m s (fun y => evaluation V h y v) 1 g

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem whittakerAxis_traceRight_delta {f : TraceQuotient F → ℂ} (hf : Continuous f)
    (he : ⇑(traceRight μ ν (axisDelta E τ L) v.val) =ᵐ[Ω] f) :
    whittakerAxis ψ m s f 1 =
      ∫ x in s, (conj (ψ x) • evaluation V h (traceAxis E τ L x)) v ∂m := by
  rw [whittakerAxis_traceRight μ ν V h v (axisDelta E τ L) ψ m s hf he,
    whittakerAxis_delta E τ L ψ m s]
  rfl

end QuadraticTwists.Hilbert.Hecke
