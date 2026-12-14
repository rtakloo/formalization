import QuadraticTwists.PlaneDecay
import QuadraticTwists.RetainedScales
import QuadraticTwists.StationWeight
import QuadraticTwists.InteriorTrace
import QuadraticTwists.Directions

/-! # From the full Fourier series to the active boxes of Lemma 6.1
The common period is arbitrary. The discarded frequency and box
estimates are proved here before any local Fourier hypothesis enters. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.CandidateTrace
open Real Finset Sieve DoublePoisson Poisson SaddleSum SaddleGeometry
variable {η ξ A : ℝ}

theorem truncate (T : Formula) (H : MellinBounds.Inputs)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ D K₀ : ℝ, 0 < D ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
        (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖Window.full J L i e u v - SaddleSum.sum i e v (candidates (Q^2*v))
        (CandidateSum.integral J L Q u v ξ)‖ ≤ D*K J^(-A) := by
  obtain ⟨D,K₀,hD,h⟩ := InteriorTrace.truncate T H Frequency.Directions.direct
    (Frequency.Transition.exterior_bound Frequency.Radial.direct H) hξ hx hg ha
  refine ⟨D,K₀,hD,?_⟩
  intro J L hk he Q i e u v hu hv hs
  rw [← CandidateSum.regroup]
  exact h J L hk he i e u v hu hv hs

theorem inactive (H : MellinBounds.Inputs)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ J L : Instance, 6 ≤ K J → K J = K L →
      ∀ Q u v : ℕ, 0 < u → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
        ¬ Active 32 (K J) Q v t b →
        ‖CandidateSum.piece J L Q u v t b‖ ≤ T*K J^(-(5:ℝ)) := by
  obtain ⟨P,hP,hp⟩ := small_delta H
  obtain ⟨R,hR,hr⟩ := large_delta (Frequency.Plane.estimate H) H
  refine ⟨max P R,lt_max_of_lt_left hP,?_⟩
  intro J L hk he Q u v hu hs t ht b hb hn
  obtain ⟨hc,hm,ha⟩ := scales ht hx hg hξ hs hb
  have hj := zero_lt_one.trans (weight_gt J)
  by_cases hd : K J ≤ 32*Δ Q v t b
  · have hf : 32*K J < Δ Q v t b := lt_of_not_ge (fun h => hn ⟨hd,h⟩)
    exact (hr J L hk he Q u v hu t ht b hc hm ha hf).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (hp J L hk he Q u v hu t ht b hc hm (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Only retained scales with K/32 ≤ Δ ≤ 32 K. -/
def Local (η ξ : ℝ) : Prop :=
  ∃ B K₀ : ℝ, 32 ≤ B ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
    ∀ Q u v : ℕ, 0 < u → (Q:ℝ)^2*v ≤ K J^(1-η) →
    ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      Active 32 (K J) Q v t b → Nonempty (LocalData B J L Q u v t b)

end QuadraticTwists.Arithmetic.CandidateTrace

namespace QuadraticTwists.Arithmetic.CandidateTrace
open Real Finset Sieve DoublePoisson Poisson SaddleSum SaddleGeometry
variable {η ξ : ℝ}

/-- The internal witness uses only the retained integrals at a triple.
The quantity being estimated is the original full spectrum. -/
theorem expansion (T : Formula) (H : MellinBounds.Inputs) (hξ : 0 < ξ) (hx : ξ ≤ 1/20)
    (hg : 2*ξ < η) (hl : Local η ξ) :
    ∃ B F K₀ : ℝ, 0 < B ∧ 0 ≤ F ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
        (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      Expansion J L B F (K J) i e u v (CandidateSum.integral J L Q u v ξ)
        (Window.full J L i e u v) := by
  obtain ⟨B,K₁,hB,h₁⟩ := hl
  have pb : 0 < B := by linarith
  obtain ⟨P,K₂,hP,h₂⟩ := truncate T H hξ hx hg (show (0:ℝ)<2 by norm_num)
  obtain ⟨D,hD,hd⟩ := inactive H hξ hx hg
  have pu : 0 < unitCost B := mul_pos (boxConst_pos pb) (by positivity)
  obtain ⟨K₃,h₃⟩ := StationWeight.pieces_bound H hξ hx pu
  let K₄ := D*(1+CandidateSum.bound)/unitCost B
  refine ⟨B,max P CandidateSum.bound,max (max 6 K₁) (max K₂ (max K₃ K₄)),pb,
    hP.le.trans (le_max_left _ _),?_⟩
  intro J L hk he Q i e u v hu hv hs
  obtain ⟨⟨hk₀,hk₁⟩,hk₂,hk₃,hk₄⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧
    K₂ ≤ K J ∧ K₃ ≤ K J ∧ K₄ ≤ K J by simpa only [max_le_iff] using hk)
  have hj := zero_lt_one.trans (weight_gt J)
  have hz := hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  refine ⟨(h₂ J L hk₂ he i e u v hu hv hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  intro t ht _
  refine CandidateBoxes.build J L Q u v ξ t (value J L Q u v t) (le_max_right _ _) ?_
    (h₃ J L hk₃ he u Q v hu (conductor_le i) (conductor_le e) hz t ht)
  intro b hb
  by_cases ha : Active 32 (K J) Q v t b
  · obtain ⟨d⟩ := h₁ J L hk₁ he Q u v hu hs t ht b hb ha
    have ha' : Active B (K J) Q v t b := ⟨ha.1.trans
      (mul_le_mul_of_nonneg_right hB (delta_pos ht b).le),
      ha.2.trans (mul_le_mul_of_nonneg_right hB hj.le)⟩
    exact Or.inl ⟨build ht ha' d,(normalization hu J L Q v t b).symm,rfl⟩
  · exact CandidateBoxes.inactive pb hD.le J ξ ht hk₄ (by
      rw [value,off_support (by linarith : 2 ≤ K J) (by norm_num : (4:ℝ) ≤ 32) ht ha,
        Complex.ofReal_zero,zero_mul]) (hd J L hk₀ he Q u v hu hs t ht b hb ha)

end QuadraticTwists.Arithmetic.CandidateTrace
