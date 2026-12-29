import HilbertKLLevel
import HilbertPacketOperatorEq

/-! §24. Apply the full fixed-space image and vanishing law to the
operator of a packet realized in the right representation. Equality
of the embedding range with the entire fixed space is required,
independently of which local multipliers are nonzero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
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

    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (A : WWLevelData E τ L) (hs : A.FullSupport)
    (hn : ∀ j, 3 ≤ n j)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (law : KLOperatorLaw ν W n even)

local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)

namespace PacketModel
include he hs hn law in
theorem kl_bounds :
    LinearMap.range (P.operator even kl) ≤ V ∧ Vᗮ ≤ LinearMap.ker (P.operator even kl) := by
  rw [P.operator_regular even kl he]
  exact A.kl_image hs r hn even kl law

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (e : X →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))
    (full : LinearMap.range e.toLinearMap = KLFixed ν W (wwLevelIdeal E A.R))

include he hs hn law full in
theorem kl_range : LinearMap.range (P.operator even kl) ≤ LinearMap.range e.toLinearMap := by
  rw [full]
  exact (P.kl_bounds even kl he A hs hn law).1

def restrictedOperator : X →ₗ[ℂ] X :=
  rangeRestriction (P.operator even kl) e (P.kl_range even kl he A hs hn law e full)

theorem restricted_action (v : X) :
    P.operator even kl (e v) = e (P.restrictedOperator even kl he A hs hn law e full v) :=
  rangeRestriction_action _ _ _ _

include he hs hn law full in
theorem restricted_kill (w : Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))
    (hw : ∀ v, ⟪e v,w⟫_ℂ = 0) : P.operator even kl w = 0 :=
  rangeRestriction_kill _ e full (P.kl_bounds even kl he A hs hn law).2 w hw

end PacketModel
end QuadraticTwists.Hilbert.Hecke
