import QuadraticTwists.MixedClip
import QuadraticTwists.MixedCenter
import QuadraticTwists.MixedNorm
import QuadraticTwists.PairSize

/-! # Passing from the mixed harmonic means to simultaneous size

One finite exclusion set removes the primes in either conductor as well
as the primes required for each fixed clipping parameter. Its independence
of the weight is used in both single-twist estimates and the mixed mean.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Finset Real Filter Topology

def jointPlaces (R : Pair) (j : ℕ) :=
  forbidden (first R) (forbidden (second R) (places j))

theorem jointPlaces_eq (R : Pair) (j : ℕ) :
    jointPlaces R j = places j ∪ R.D₂.q.primeFactors ∪ R.D₁.q.primeFactors := by
  rw [jointPlaces,forbidden_eq,forbidden_eq]
  rfl

theorem jointPlaces_prime (R : Pair) (j : ℕ) : ∀ p ∈ jointPlaces R j, Nat.Prime p := by
  rw [jointPlaces_eq]
  intro p hp
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with h|h
    · exact places_prime j p h
    · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

theorem places_subset_jointPlaces (R : Pair) (j : ℕ) : places j ⊆ jointPlaces R j := by
  rw [jointPlaces_eq]
  exact subset_union_left.trans subset_union_left

theorem jointPlaces_first (R : ℕ → Pair) (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (j k : ℕ) :
    forbidden (first (R k)) (jointPlaces (R 0) j) = jointPlaces (R 0) j := by
  rw [forbidden_eq,jointPlaces_eq,show (first (R k)).D = (R 0).D₁ from h₁ k]
  exact union_eq_left.mpr subset_union_right

theorem jointPlaces_second (R : ℕ → Pair) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂) (j k : ℕ) :
    forbidden (second (R k)) (jointPlaces (R 0) j) = jointPlaces (R 0) j := by
  rw [forbidden_eq,jointPlaces_eq,show (second (R k)).D = (R 0).D₂ from h₂ k]
  exact union_eq_left.mpr (subset_union_right.trans subset_union_left)

variable (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (hm : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      (∀ k, forbidden (first (R k)) P = P) → (∀ k, forbidden (second (R k)) P = P) →
      MixedMeans R P Projection.θ)
    (hproj : ∀ j : ℕ, 0 < j →
      ProjectedEstimates R (fun k => tilted (R k).F j (T.pos k)) (jointPlaces (R 0) j))
include E H F T D hw h₁ h₂ hm hproj

/-- The mixed polynomial moments supply the covariance for the same law
and the same excluded primes as the two single-twist remainders. -/
theorem pair_remainder_of_mixed_means (j : ℕ) (hj : 0 < j) :
    PairRemainder R (fun k => tilted (R k).F j (T.pos k)) (jointPlaces (R 0) j) := by
  let P := jointPlaces (R 0) j
  have hp := jointPlaces_prime (R 0) j
  have hsub := places_subset_jointPlaces (R 0) j
  have hl := fixed_subpower (left R) hw h₁
  have hr := fixed_subpower (right R) hw h₂
  refine ⟨projection_remainder_on (left R) E H F T D hj P hp hsub hw
    (Eventually.of_forall fun k => (R k).admissible₁) hl,
    projection_remainder_on (right R) E H F T D hj P hp hsub hw
    (Eventually.of_forall fun k => (R k).admissible₂) hr,?_,hproj j hj⟩
  exact clipped_mixed_on R E H F T D hj P hp hsub hw hl hr
    (hm P hp (jointPlaces_first R h₁ j) (jointPlaces_second R h₂ j))

/-- Simultaneous nonvanishing for a fixed pair of distinct twists. -/
theorem pair_of_mixed_means :
    Moments.Lower (fun k => min (((R k).simultaneous.card:ℝ)/(R k).F.d)
      (∑ i ∈ (R k).simultaneous, weight (R k).F i)) (1 / 10^16) := by
  apply pair_density R E T hw (fixed_subpower (left R) hw h₁) (fixed_subpower (right R) hw h₂)
  intro j hj
  exact ⟨jointPlaces (R 0) j,jointPlaces_prime (R 0) j,
    pair_remainder_of_mixed_means R E H F T D hw h₁ h₂ hm hproj j hj⟩

/-- The same lower bound holds when both central values must strictly
exceed the logarithmic threshold, for every positive exponent loss. -/
theorem pair_size_of_mixed_means {ε : ℝ} (he : 0 < ε) :
    Moments.Lower (fun k =>
      let s := pairSize (R k) ε
      min ((s.card:ℝ)/(R k).F.d) (∑ i ∈ s, weight (R k).F i)) (1 / 10^16) := by
  apply both T (fun k => pairSize (R k) ε)
  intro j hj
  let P := jointPlaces (R 0) j
  let μ := fun k => tilted (R k).F j (T.pos k)
  have hp := jointPlaces_prime (R 0) j
  have hsub := places_subset_jointPlaces (R 0) j
  have hl := fixed_subpower (left R) hw h₁
  have hr := fixed_subpower (right R) hw h₂
  have h := pair_data R μ P (assemble_pair R μ P E hw hl hr hp
    (pair_remainder_of_mixed_means R E H F T D hw h₁ h₂ hm hproj j hj))
  refine h.joint_size (fun k => largeValues (left R k) ε)
    (fun k => largeValues (right R k) ε) ?_ ?_
  · simpa only [largeValues,mem_filter,mem_univ,true_and] using
      clipped_miss_on (left R) E H F T D hj P hp hsub he hw
        (Eventually.of_forall fun k => (R k).admissible₁) hl
  · simpa only [largeValues,mem_filter,mem_univ,true_and] using
      clipped_miss_on (right R) E H F T D hj P hp hsub he hw
        (Eventually.of_forall fun k => (R k).admissible₂) hr

end QuadraticTwists.Arithmetic.Joint
