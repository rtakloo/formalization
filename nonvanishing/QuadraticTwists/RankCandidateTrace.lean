import QuadraticTwists.RankCandidateDecay
import QuadraticTwists.CandidateTrace

/-! # The negligible differentiated boxes of a candidate, §21.1

A retained box of a candidate lies in the dyadic window, so its
logarithmic size is bounded by four times the tilt; the decay estimates
of `RankCandidateDecay` then apply to it.  Away from the critical
discriminant the differentiated piece is negligible.
-/
noncomputable section
namespace QuadraticTwists.SaddleGeometry.Rank
open Real Finset Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum SaddleCut SaddleGeometry
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)

variable {Q : ℕ} {ξ : ℝ}

/-- The logarithmic size of a retained box of a candidate. -/
theorem box_range (J : Instance) {v : ℕ} {t : Triple} {b : Grid}
    (hd : Window.Data (K J) Q v ξ) (hK : 1 + Window.κ^2 ≤ K J)
    (hb : b ∈ CandidateSum.boxes J Q v ξ t) {u : ℕ} (hu : 0 < u)
    (hul : (u:ℝ) ≤ K J) (hTK : Real.log (K J) ≤ T J) :
    |Real.log ((u:ℝ) * M b)| ≤ 4 * T J ∧ |Real.log (N b)| ≤ 4 * T J :=
  Frequency.Rank.box_log J hd hK (mem_filter.mp hb).1 hu hul hTK

/-- **A differentiated candidate with small discriminant is
negligible.** -/
theorem small_delta (I : Frequency.RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) :
    ∃ S K₀ : ℝ, 0 < S ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ Q u v : ℕ, 0 < u → (u:ℝ) ≤ K J → Window.Data (K J) Q v ξ →
      ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      C v t b ≤ 4*π*K J^(3/2:ℝ) → √(M b*N b) ≤ K J^3 → Δ Q v t b < K J/32 →
      ‖CandidateSum.Rank.piece J j l Q u v t b‖ ≤ S*K J^(-(5:ℝ)) := by
  obtain ⟨S,K₁,hS,h⟩ := Frequency.Rank.near_decay I st hgs j l 4 (by norm_num : (0:ℝ) < 8)
  refine ⟨S,max (max 6 (1+Window.κ^2)) K₁,hS,?_⟩
  intro J hk hT hTe hell Q u v hu hul hd t ht b hb hc hbx hδ'
  obtain ⟨⟨hk6,hκ⟩,hk1⟩ := (show (6 ≤ K J ∧ 1+Window.κ^2 ≤ K J) ∧ K₁ ≤ K J by
    simpa only [max_le_iff] using hk)
  have hp : 0 < K J := by linarith
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    refine Real.log_le_log hp (le_mul_of_one_le_right hp.le ?_)
    exact_mod_cast (J.D.positive)
  obtain ⟨hb1,hb2⟩ := box_range J hd hκ hb hu hul hTK
  obtain ⟨hc',hab,hδ⟩ := discriminant ht b
  have hh := h J hk1 hT hTe hell u hu b hb1 hb2 _ _ _ hc' hc hab
    (hδ.le.trans (pow_le_pow_left₀ (delta_pos ht b).le hδ'.le 2))
  rw [normalization J hT j l hu,normalized,← show (Petersson.order J:ℝ) = K J-1 by
    linarith [Petersson.order_eq J],norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul ((div_le_self (Real.sqrt_nonneg _) (by linarith [Real.two_le_pi])).trans hbx)
    ((div_le_self (norm_nonneg _) (by norm_num : 1 ≤ ‖(2:ℂ)‖)).trans hh)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show K J^3 = K J^(3:ℝ) by norm_cast,mul_left_comm,← Real.rpow_add hp]
  norm_num

/-- **A differentiated candidate with large discriminant is
negligible.** -/
theorem large_delta (I : Frequency.RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) :
    ∃ S K₀ : ℝ, 0 < S ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ Q u v : ℕ, 0 < u → (u:ℝ) ≤ K J → Window.Data (K J) Q v ξ →
      ∀ t, Candidate (Q^2*v) t → ∀ b ∈ CandidateSum.boxes J Q v ξ t,
      C v t b ≤ 4*π*K J^(3/2:ℝ) → √(M b*N b) ≤ K J^3 →
      |B' Q t b| ≤ 8*C v t b → 32*K J < Δ Q v t b →
      ‖CandidateSum.Rank.piece J j l Q u v t b‖ ≤ S*K J^(-(5:ℝ)) := by
  obtain ⟨S,K₁,hS,h⟩ := Frequency.Rank.large_decay I st hgs j l 4 (by norm_num : (0:ℝ) < 8)
  refine ⟨S,max (max 6 (1+Window.κ^2)) K₁,hS,?_⟩
  intro J hk hT hTe hell Q u v hu hul hd t ht b hb hc hbx hB hδ'
  obtain ⟨⟨hk6,hκ⟩,hk1⟩ := (show (6 ≤ K J ∧ 1+Window.κ^2 ≤ K J) ∧ K₁ ≤ K J by
    simpa only [max_le_iff] using hk)
  have hp : 0 < K J := by linarith
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    refine Real.log_le_log hp (le_mul_of_one_le_right hp.le ?_)
    exact_mod_cast (J.D.positive)
  obtain ⟨hb1,hb2⟩ := box_range J hd hκ hb hu hul hTK
  obtain ⟨hc',_,hδ⟩ := discriminant ht b
  have hh := h J hk1 hT hTe hell u hu b hb1 hb2 _ _ _ hc' hc hB
    ((pow_le_pow_left₀ (by positivity) hδ'.le 2).trans_eq hδ.symm)
  rw [normalization J hT j l hu,normalized,← show (Petersson.order J:ℝ) = K J-1 by
    linarith [Petersson.order_eq J],norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul ((div_le_self (Real.sqrt_nonneg _) (by linarith [Real.two_le_pi])).trans hbx)
    ((div_le_self (norm_nonneg _) (by norm_num : 1 ≤ ‖(2:ℂ)‖)).trans hh)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show K J^3 = K J^(3:ℝ) by norm_cast,mul_left_comm,← Real.rpow_add hp]
  norm_num

end QuadraticTwists.SaddleGeometry.Rank
