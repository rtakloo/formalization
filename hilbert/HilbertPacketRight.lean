import HilbertRegularIntegral
import HilbertTraceUnimodular
import HilbertPacketLines

/-! §24. For the arithmetic right action, the integrated packet operator
satisfies the convolution identity on all compact indicators. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite trace_product_haar trace_product_right

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ} (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))

theorem PacketModel.trace_convolution (he : P.ρ = traceRight (finitePGLHaar F) ν) :
    TraceConvolution (finitePGLHaar F) ν (finitePGLTest r E (originalTests E τ L)) n even
      (P.operator even kl) := by
  intro s ht
  exact rightRegular_integral (diagonalPGL F).range ((finitePGLHaar F).prod (Measure.pi ν))
    (product_test_cont (finite_pgl_regular r E (originalTests E τ L)).1 n even)
    (group_test_integrable even kl r L) P.ρ P.cont he ht.measurableSet
    (ht.measure_lt_top (μ:=traceVolume (finitePGLHaar F) ν)).ne

end QuadraticTwists.Hilbert.Hecke
