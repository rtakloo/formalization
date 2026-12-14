import QuadraticTwists.MixedLimit
import QuadraticTwists.MixedPair

/-! # Theorem 1.1 for a fixed pair, conditional on the projection estimates

Both the strict size event and nonvanishing follow under the very same
projection hypotheses. The covariance of the mollified central values
comes from the proof of Proposition 12.1. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Finset Filter Topology

variable (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hproj : ∀ j : ℕ, 0 < j →
      ProjectedEstimates R (fun k => tilted (R k).F j (T.pos k)) (jointPlaces (R 0) j))

include E H F d hw h₁ h₂ T D hproj

theorem pair_of_projection :
    Moments.Lower (fun k => min (((R k).simultaneous.card:ℝ)/(R k).F.d)
      (∑ i ∈ (R k).simultaneous, weight (R k).F i)) (1 / 10^16) := by
  apply pair_of_mixed_means R E H F T D hw h₁ h₂ _ hproj
  exact fun P hp hf hg => mixed_means R E H F d hw h₁ h₂ P hp hf hg
    (by norm_num [Projection.θ]) (by norm_num [Projection.θ])

theorem pair_size_of_projection {ε : ℝ} (he : 0 < ε) :
    Moments.Lower (fun k =>
      let s := pairSize (R k) ε
      min ((s.card:ℝ)/(R k).F.d) (∑ i ∈ s, weight (R k).F i)) (1 / 10^16) := by
  apply pair_size_of_mixed_means R E H F T D hw h₁ h₂ _ hproj he
  exact fun P hp hf hg => mixed_means R E H F d hw h₁ h₂ P hp hf hg
    (by norm_num [Projection.θ]) (by norm_num [Projection.θ])

end QuadraticTwists.Arithmetic.Joint
