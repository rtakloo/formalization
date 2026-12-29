import HilbertTraceIntegral
import HilbertPacketRight

/-! §24. The packet and the full-space operator use the very same
integral once their underlying representations are identified. -/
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

theorem PacketModel.operator_regular (he : P.ρ = traceRight (finitePGLHaar F) ν) :
    let f := finitePGLTest r E (originalTests E τ L)
    let hf := finite_pgl_regular r E (originalTests E τ L)
    P.operator even kl = traceIntegral (finitePGLHaar F) ν f hf.1 hf.2 n even kl := by
  intro f hf
  apply LinearMap.ext
  intro v
  let dg := (finitePGLHaar F).prod (Measure.pi ν)
  change (∫ g, wwGroupTest E τ L r n even g • P.ρ g v ∂dg) =
    ∫ g, wwGroupTest E τ L r n even g • traceRight (finitePGLHaar F) ν g v ∂dg
  rw [he]

end QuadraticTwists.Hilbert.Hecke
