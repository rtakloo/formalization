import QuadraticTwists.PairMoments
import QuadraticTwists.PairLeakage
import QuadraticTwists.ClippedMiss

/-! # Simultaneous size of the two central values

The mixed moment and projected estimates are the same as in the nonvanishing
argument. The bounds on the absolute first moments missed by the strict
thresholds are obtained separately for each of the two twists.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Finset Real Filter Topology

def largeValues (J : Instance) (ε : ℝ) : Finset (Fin J.F.d) :=
  univ.filter fun i => log (K J) ^ (-(1/2:ℝ)-ε) < ‖J.X.central i‖

def pairSize (R : Pair) (ε : ℝ) : Finset (Fin R.F.d) :=
  largeValues (first R) ε ∩ largeValues (second R) ε

theorem mem_pairSize (R : Pair) (ε : ℝ) (i : Fin R.F.d) :
    i ∈ pairSize R ε ↔ log (K (first R)) ^ (-(1/2:ℝ)-ε) < ‖R.X.central i‖ ∧
      log (K (first R)) ^ (-(1/2:ℝ)-ε) < ‖R.Y.central i‖ := by
  simp [pairSize,largeValues,K,first,second]

/-- For every positive exponent loss, the simultaneous strict size event
has lower density at least 10⁻¹⁶ in both measures under the mixed moment
and projected estimates for each fixed clipped law. -/
theorem pair_size_of_cross_estimates (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan) {ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (right R k))) atTop (𝓝 0))
    (hc : ∀ j : ℕ, 0 < j →
      let μ := fun k => tilted (R k).F j (T.pos k)
      Cov R μ (LeftV R (places j)) (RightV R (places j)) 1 ∧ ProjectedEstimates R μ (places j)) :
    Moments.Lower (fun k =>
      let s := pairSize (R k) ε
      min ((s.card:ℝ)/(R k).F.d) (∑ i ∈ s, weight (R k).F i)) (1 / 10^16) := by
  apply both T (fun k => pairSize (R k) ε)
  intro j hj
  let μ := fun k => tilted (R k).F j (T.pos k)
  have hs₁ : ∀ᶠ k in atTop, sign (R k).F (R k).D₁ = 1 :=
    Eventually.of_forall fun k => (R k).admissible₁
  have hs₂ : ∀ᶠ k in atTop, sign (R k).F (R k).D₂ = 1 :=
    Eventually.of_forall fun k => (R k).admissible₂
  have h := pair_data R μ (places j) (assemble_pair R μ (places j) E hw hl hr
    (places_prime j) ⟨projection_remainder (left R) E H F T D hj hw hs₁ hl,
      projection_remainder (right R) E H F T D hj hw hs₂ hr,(hc j hj).1,(hc j hj).2⟩)
  refine h.joint_size (fun k => largeValues (left R k) ε)
    (fun k => largeValues (right R k) ε) ?_ ?_
  · simpa only [largeValues,mem_filter,mem_univ,true_and] using
      clipped_miss (left R) E H F T D hj he hw hs₁ hl
  · simpa only [largeValues,mem_filter,mem_univ,true_and] using
      clipped_miss (right R) E H F T D hj he hw hs₂ hr

end QuadraticTwists.Arithmetic.Joint
