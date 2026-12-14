import QuadraticTwists.DetectorLimits

/-! # Theorem 1.1 conditional on the remaining detector estimates

The two premises concern harmonic averages of explicit forms before
ordinary counting or clipping. The statement uses both normalized
probabilities and the strict threshold at the same exponent loss.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Finset Filter Topology

def BothProbabilities (R : ℕ → Pair) (s : ∀ k, Finset (Fin (R k).F.d)) :=
  Moments.Lower (fun k => min (((s k).card:ℝ)/(R k).F.d)
    ((∑ i ∈ s k, weight (R k).F i) / ∑ i, weight (R k).F i)) (1 / 10^16)

theorem both_probabilities (R : ℕ → Pair) (T : Inputs (fun k => (R k).F))
    (s : ∀ k, Finset (Fin (R k).F.d))
    (h : Moments.Lower (fun k => min (((s k).card:ℝ)/(R k).F.d)
      (∑ i ∈ s k, weight (R k).F i)) (1 / 10^16)) : BothProbabilities R s := by
  have hu : Moments.Lower (fun k => ∑ i ∈ s k, weight (R k).F i) (1 * (1 / 10^16)) := by
    rw [one_mul]
    intro p hp
    exact (h p hp).mono fun k hk => (lt_min_iff.mp hk).2
  have hv := Moments.lower_ratio hu (harmonic_mass T) zero_lt_one
  intro p hp
  filter_upwards [h p hp,hv p hp] with k hk ht
  exact lt_min (lt_min_iff.mp hk).1 ht

theorem pair_of_detector_bounds (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport)
    (hc : ∀ j : ℕ, 0 < j → DetectorCorrelations R (jointPlaces (R 0) j))
    (hp : ∀ j : ℕ, 0 < j → DetectorPowers (left R) (jointPlaces (R 0) j) ∧
      DetectorPowers (right R) (jointPlaces (R 0) j)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) := by
  have hproj (j : ℕ) (hj : 0 < j) := project_harmonic R E H F T D hw h₁ h₂ hj
    (jointPlaces (R 0) j) (jointPlaces_prime (R 0) j) (places_subset_jointPlaces (R 0) j)
    (detector_products R E H.first.petersson H.hecke d hw h₁ h₂ _)
    (hc j hj) (hp j hj).1 (hp j hj).2
  exact ⟨both_probabilities R T _ (pair_of_projection R E H F d hw h₁ h₂ T D hproj),
    fun ε he => both_probabilities R T _
      (pair_size_of_projection R E H F d hw h₁ h₂ T D hproj he)⟩

/-- The arithmetic transfer assumptions of the reduction in expanded form.
Neither covariance of V nor first and second moments of U are inputs. -/
theorem pair_from_formulas (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (D : Ramanujan)
    (hω : ∀ k i, 0 < weight (R k).F i)
    {L : ∀ k, Fin (R k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (R k).F) A)
    (hsym : SymmetricSquare (fun k => (R k).F) L)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport)
    (hc : ∀ j : ℕ, 0 < j → DetectorCorrelations R (jointPlaces (R 0) j))
    (hp : ∀ j : ℕ, 0 < j → DetectorPowers (left R) (jointPlaces (R 0) j) ∧
      DetectorPowers (right R) (jointPlaces (R 0) j)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) :=
  pair_of_detector_bounds R E H F
    (from_formulas (left R) H.first.petersson hw hω heich hsym) D hw h₁ h₂ d hc hp

end QuadraticTwists.Arithmetic.Joint
