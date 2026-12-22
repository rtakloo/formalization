import QuadraticTwists.StationaryPhase
import QuadraticTwists.ContourShift
import QuadraticTwists.DivisorGrowth

/-! Lemma 6.1 with the analytic shift and elementary divisor estimate supplied. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.StationaryPhase
open Real Sieve TraceError DoublePoisson Poisson
variable {η ε : ℝ}

theorem lemma_6_1_from_formulas (hη : 0 < η) (he : 0 < ε)
    (hp : DoublePoisson.Formula) (hf : Active.Fourier) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
      (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖Window.full J L i e u v - SaddleSum.main J L (K J) i e u v‖ ≤
        C * ((Q:ℝ) / √((J.D.q:ℝ)*L.D.q)) * K J ^ (-(3/2:ℝ)+ε) * ((Q:ℝ)^2*v) :=
  lemma_6_1 hη he ⟨MellinBounds.inputs_hold, hp, hf⟩ Cost.divisorBound

end QuadraticTwists.Arithmetic.StationaryPhase
