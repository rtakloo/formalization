import HilbertKLShell
import HilbertPowerPacket
import HilbertContinuousReps

/-! §24. The same shell line and its simultaneous continuous
representative work at every tuple of Hecke exponents. The
representation and the ambient finite level are unchanged. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right traceVolume_openPos

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l (fun _ => 0) x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (low : ∀ i u, P.fixedVector A i u ∈ W)

local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
namespace PacketModel

variable (powers : P.AllPowers) (r : Places S K → ℕ)

theorem atPowers_shell :
    (P.atPowers powers r).shellIn A he bad low = P.shellIn A he bad low := rfl

theorem atPowers_evaluation (reps : ContinuousReps V) (i : ι) (y : TraceQuotient F) :
    evaluation V reps y ((P.atPowers powers r).shellIn A he bad low i) =
      evaluation V reps y (P.shellIn A he bad low i) := rfl

end PacketModel
end QuadraticTwists.Hilbert.Hecke
