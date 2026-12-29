import HilbertPacketSpan
import HilbertPacketRestriction

/-! Knightly–Li §3.3, equation (8), in the arithmetic quotient.
The relative data put each pure vector in the designated cuspidal
lowest-weight space and exhaust its level-fixed part. The opposite
inclusion follows from the tensor action. The submodule, inclusion
and tensor maps then require no separate realization choices. No
condition discards summands with a vanishing test multiplier. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (low : ∀ i u, P.fixedVector A i u ∈ W)
    (exhaust : KLFixed ν W (wwLevelIdeal E A.R) ≤ P.fixedSpan A)
local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)

namespace PacketModel

include he bad low in
theorem vector_mem_level (i : l) (u : ∀ w, A.localFixed i.val w) :
    P.fixedVector A i u ∈ V := by
  apply (A.wwLevel.kl_fixed_mem _).mpr
  refine ⟨low i u,?_⟩
  rw [← he]
  exact P.vector_fixed A bad i u

include he bad low exhaust in
theorem full_fixed_span : P.fixedSpan A = V :=
  P.fixedSpan_eq A V (P.vector_mem_level A he bad low) exhaust

def canonicalPacket : PacketSpace P A (V).subtypeₗᵢ :=
  P.spaceOfSpan A V (P.vector_mem_level A he bad low) exhaust

end PacketModel
end QuadraticTwists.Hilbert.Hecke
