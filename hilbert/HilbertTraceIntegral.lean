import HilbertRegularIntegral
import HilbertTraceUnimodular
import HilbertAmbientOperator
import HilbertArithmeticExpansion

/-! §24. The right convolution operator on the full quotient space
before choosing any spectral realization or any finite subspace.
The identity on indicators holds at all product Haar scales. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite trace_product_haar trace_product_right

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    (f : FinitePGL F → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))

local notation "dg" => Measure.prod μ (Measure.pi ν)
local notation "H" => Lp ℂ 2 (traceVolume μ ν)

def traceIntegral : H →ₗ[ℂ] H :=
  isometricIntegral (G:=TraceGroup F) (μ:=dg) (f:=productTest f n even)
    (traceRight μ ν) (traceRight_continuous μ ν) (product_test_cont hf n even)
    (product_test_integrable (μ:=μ) (ν:=ν) hf hs n even kl)

theorem traceIntegral_convolution :
    TraceConvolution μ ν f n even (traceIntegral μ ν f hf hs n even kl) := by
  intro s ht
  exact rightRegular_integral (diagonalPGL F).range dg (product_test_cont hf n even)
    (product_test_integrable (μ:=μ) (ν:=ν) hf hs n even kl) (traceRight μ ν)
    (traceRight_continuous μ ν) rfl ht.measurableSet (ht.measure_lt_top (μ:=traceVolume μ ν)).ne

end QuadraticTwists.Hilbert.Hecke
