import QuadraticTwists.RankExpansion

/-! # From the differentiated window to its active boxes, §21.1

This is the §6 passage `CandidateTrace` with the differentiated kernel.
The frequency truncation of `Frequency.Rank.truncate` supplies the
omitted part, `CandidateSum.Rank.regroup` turns the surviving sum into a
sum over candidate triples, `inactive` discards every retained box away
from the critical discriminant, and `StationWeight.Rank.pieces_bound`
pays for the dyadic partition of the stationary weights.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.CandidateTrace.Rank
open Real Finset Sieve DoublePoisson Poisson SaddleSum SaddleGeometry
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
variable {η ξ : ℝ}

/-- The surviving sum of the differentiated window, grouped by
candidate triples. -/
theorem truncate (I : Frequency.RadialIBP) (H : Frequency.Nonstationary)
    (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (F : DoublePoisson.Formula) (j l : ℕ) {R : ℝ}
    (hξ : 0 < ξ) (hsm : ξ ≤ 1/20) (hg : 2*ξ < η) (hR : 0 < R) :
    ∃ (C K₀ : ℝ), 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 2 < T J → 2 < K J →
      2 ≤ ell J → ((⌈(R+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ ell J →
      T J = Real.log (K J * (J.D.q:ℝ)) →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (e : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖DoublePoisson.Rank.full J i e j l u v - SaddleSum.sum i e v
        (candidates (Q^2*v)) (CandidateSum.Rank.integral J j l Q u v ξ)‖
        ≤ C * K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := Frequency.Rank.truncate I H st hgs F j l hξ hsm hg hR
  refine ⟨C,K₀,hC,?_⟩
  intro J hk hT hK hell hell' hTe Q D E i e h₁ h₂ hχ hψ u v hu hul hv hs
  rw [← CandidateSum.Rank.regroup]
  exact h J hk hT hK hell hell' hTe Q D E i e h₁ h₂ hχ hψ u v hu hul hv hs

/-- Every retained differentiated box away from the critical
discriminant is negligible. -/
theorem inactive (I : Frequency.RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ S K₀ : ℝ, 0 < S ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ Q u v : ℕ, 0 < u → (u:ℝ) ≤ K J → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
        ¬ Active 32 (K J) Q v t b →
        ‖CandidateSum.Rank.piece J j l Q u v t b‖ ≤ S*K J^(-(5:ℝ)) := by
  obtain ⟨P,K₁,hP,hp⟩ := SaddleGeometry.Rank.small_delta (ξ := ξ) I st hgs j l
  obtain ⟨R,K₂,hR,hr⟩ := SaddleGeometry.Rank.large_delta (ξ := ξ) I st hgs j l
  refine ⟨max P R,max 6 (max K₁ K₂),lt_max_of_lt_left hP,?_⟩
  intro J hk hT hTe hell Q u v hu hul hs t ht b hb hn
  obtain ⟨hk₆,hk₁,hk₂⟩ := (show 6 ≤ K J ∧ K₁ ≤ K J ∧ K₂ ≤ K J by
    simpa only [max_le_iff] using hk)
  obtain ⟨hc,hm,ha⟩ := scales ht hx hg hξ hs hb
  have hj := zero_lt_one.trans (weight_gt J)
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨(weight_gt J).le,by exact_mod_cast SaddleCut.q_pos ht,
      by exact_mod_cast SaddleCut.v_pos ht,hs.trans ?_,hx⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (weight_gt J).le (show 1-η ≤ 1 by linarith)
  by_cases hδ : K J ≤ 32*Δ Q v t b
  · have hf : 32*K J < Δ Q v t b := lt_of_not_ge (fun h => hn ⟨hδ,h⟩)
    exact (hr J hk₂ hT hTe hell Q u v hu hul hd t ht b hb hc hm ha hf).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (hp J hk₁ hT hTe hell Q u v hu hul hd t ht b hb hc hm
    (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Only retained scales with `K/32 ≤ Δ ≤ 32K`. -/
def Local (j l : ℕ) (η ξ : ℝ) : Prop :=
  ∃ B K₀ : ℝ, 32 ≤ B ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
    T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
    ∀ Q u v : ℕ, 0 < u → (u:ℝ) ≤ K J → (Q:ℝ)^2*v ≤ K J^(1-η) →
    ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      Active 32 (K J) Q v t b →
      Nonempty (SaddleGeometry.Rank.LocalData B J j l Q u v t b)

end QuadraticTwists.Arithmetic.CandidateTrace.Rank

namespace QuadraticTwists.Arithmetic.CandidateTrace.Rank
open Real Finset Sieve DoublePoisson Poisson SaddleSum SaddleGeometry
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
variable {η ξ : ℝ}

/-- **The differentiated window, expanded over its active boxes.** -/
theorem expansion (I : Frequency.RadialIBP) (N : Frequency.Nonstationary)
    (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (F : DoublePoisson.Formula) (j l : ℕ)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (hl : Local j l η ξ) :
    ∃ B G K₀ : ℝ, 0 < B ∧ 0 ≤ G ∧ ∀ J : Instance, K₀ ≤ K J → 2 < T J →
      2 < K J → 2 ≤ ell J → ((⌈(2+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ ell J →
      T J = Real.log (K J * (J.D.q:ℝ)) →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (e : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      SaddleSum.Rank.Expansion J j l B G i e u v
        (CandidateSum.Rank.integral J j l Q u v ξ)
        (DoublePoisson.Rank.full J i e j l u v) := by
  obtain ⟨B,K₁,hB,h₁⟩ := hl
  have pb : 0 < B := by linarith
  obtain ⟨P,K₂,hP,h₂⟩ := truncate I N st hgs F j l hξ hx hg
    (show (0:ℝ) < 2 by norm_num)
  obtain ⟨D₀,K₃,hD,hd⟩ := inactive I st hgs j l hξ hx hg
  have pu : 0 < unitCost B := mul_pos (boxConst_pos pb) (by positivity)
  obtain ⟨K₄,h₄⟩ := StationWeight.Rank.pieces_bound st hgs hξ hx pu j l
  let K₅ := D₀*(1+CandidateSum.bound)/unitCost B
  refine ⟨B,max P CandidateSum.bound,
    max (max 6 K₁) (max K₂ (max K₃ (max K₄ K₅))),pb,
    hP.le.trans (le_max_left _ _),?_⟩
  intro J hk hT hK hell hell' hTe Q D E i e h₁' h₂' hχ hψ u v hu hul hv hs
  obtain ⟨⟨hk₀,hk₁⟩,hk₂,hk₃,hk₄,hk₅⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧
    K₂ ≤ K J ∧ K₃ ≤ K J ∧ K₄ ≤ K J ∧ K₅ ≤ K J by
      simpa only [max_le_iff] using hk)
  have hj := zero_lt_one.trans (weight_gt J)
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hz := hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  refine ⟨(h₂ J hk₂ hT hK hell hell' hTe Q D E i e h₁' h₂' hχ hψ u v hu hul
    hv hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  intro t ht _
  refine CandidateBoxes.Rank.build J j l Q u v ξ t
    (SaddleGeometry.Rank.value J j l Q u v t) (le_max_right _ _) ?_
    (h₄ J hk₄ hT1 hTe hell u Q v hu hul (h₁' ▸ SaddleSum.conductor_le i) hz t ht)
  intro b hb
  by_cases ha : Active 32 (K J) Q v t b
  · obtain ⟨d⟩ := h₁ J hk₁ hT1 hTe hell Q u v hu hul hs t ht b hb ha
    have ha' : Active B (K J) Q v t b := ⟨ha.1.trans
      (mul_le_mul_of_nonneg_right hB (delta_pos ht b).le),
      ha.2.trans (mul_le_mul_of_nonneg_right hB hj.le)⟩
    exact Or.inl ⟨SaddleGeometry.Rank.build ht ha' d,
      (SaddleGeometry.Rank.normalization J hT1 j l hu Q v t b).symm,rfl⟩
  · exact CandidateBoxes.inactive pb hD.le J ξ ht hk₅ (by
      rw [SaddleGeometry.Rank.value,
        off_support (by linarith : 2 ≤ K J) (by norm_num : (4:ℝ) ≤ 32) ht ha,
        Complex.ofReal_zero,zero_mul])
      (hd J hk₃ hT1 hTe hell Q u v hu hul hs t ht b hb ha)

end QuadraticTwists.Arithmetic.CandidateTrace.Rank
