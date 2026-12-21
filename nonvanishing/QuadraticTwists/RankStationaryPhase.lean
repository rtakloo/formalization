import QuadraticTwists.RankActiveLocal

/-! # Lemma 6.1 for the differentiated window, §21.1

Everything the differentiated window needs is now in place, so the
statement of §6 can be assembled for it.  Because the tilt is
`T J = log (K J · q)` by definition and `ell J = K J / 2`, every
auxiliary hypothesis on the tilt and on the weight parameter is a
threshold on the weight alone.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.StationaryPhase.Rank
open Real Sieve TraceError DoublePoisson Poisson
open Arithmetic.MellinBounds (ell twice_ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
variable {η ε : ℝ}

/-- The inputs from outside §21.1. -/
structure Inputs : Prop where
  poisson : DoublePoisson.Formula
  fourier : Active.Fourier
  radial : Frequency.RadialIBP
  nonstationary : Frequency.Nonstationary
  stirling : DiffTrace.StirlingRatio
  shift : DiffTrace.GaussianShift

theorem tilt_eq (J : Instance) : T J = Real.log (K J * (J.D.q:ℝ)) := rfl

theorem exp_two : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

theorem tilt_large {J : Instance} (hk : 8 ≤ K J) : 2 < T J := by
  have hq : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hp : (0:ℝ) < K J := by linarith
  have h : Real.exp 2 < K J * (J.D.q:ℝ) := by
    have := exp_two
    nlinarith
  rw [tilt_eq]
  exact (Real.lt_log_iff_exp_lt (by nlinarith)).mpr h

/-- **The differentiated window, expanded over the active boxes of
every candidate.** -/
theorem expansion (hη : 0 < η) (H : Inputs) (j l : ℕ) :
    ∃ B G K₀ : ℝ, 0 < B ∧ 0 ≤ G ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (e : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ∃ I : SaddleSum.Triple → ℂ, SaddleSum.Rank.Expansion J j l B G i e u v I
        (DoublePoisson.Rank.full J i e j l u v) := by
  let ξ := min (η/20) (1/40)
  have hp : 0 < ξ := by unfold ξ; positivity
  have hx : ξ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  have hg : 2*ξ < η := by linarith [show ξ ≤ η/20 from min_le_left _ _]
  obtain ⟨B,G,K₀,hB,hG,h⟩ := CandidateTrace.Rank.expansion H.radial
    H.nonstationary H.stirling H.shift H.poisson j l hp hx hg
    (Active.Rank.local_data H.stirling H.shift H.fourier j l hp hx hg)
  refine ⟨B,G,max (max 8 K₀) (2*((⌈(2+4)/(ξ/2)+2⌉₊:ℝ)+1)),hB,hG,?_⟩
  intro J hk Q D E i e h₁ h₂ hχ hψ u v hu hul hv hs
  obtain ⟨⟨hk₈,hk₀⟩,hk₁⟩ := (show (8 ≤ K J ∧ K₀ ≤ K J) ∧
    2*((⌈(2+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ K J by simpa only [max_le_iff] using hk)
  have hT := tilt_large hk₈
  have hell : (2:ℝ) ≤ ell J := by
    have := twice_ell J
    linarith
  have hell' : ((⌈(2+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ ell J := by
    have := twice_ell J
    linarith
  exact ⟨CandidateSum.Rank.integral J j l Q u v ξ,
    h J hk₀ hT (by linarith) hell hell' (tilt_eq J) Q D E i e h₁ h₂ hχ hψ
      u v hu hul hv hs⟩

/-- **The differentiated analogue of Lemma 6.1.**  The main term is the
explicit signed sum over all candidate triples, with both differentiated
weights at the stationary point. -/
theorem lemma_rank (hη : 0 < η) (he : 0 < ε) (H : Inputs)
    (h : Cost.DivisorBound) (j l : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (e : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖DoublePoisson.Rank.full J i e j l u v -
        StationWeight.Rank.rankMain J j l i e u v‖ ≤
        C * SaddleSum.amp Q D E * K J ^ (-(3/2:ℝ)+ε) * ((Q:ℝ)^2*v) := by
  obtain ⟨B,G,K₀,hB,hG,h₀⟩ := expansion hη H j l
  obtain ⟨C,hC,hc⟩ := SaddleSum.Rank.summed_remainder h he hB hG
  refine ⟨C,max 2 K₀,hC,?_⟩
  intro J hk Q D E i e h₁ h₂ hχ hψ u v hu hul hv hs
  obtain ⟨I,hi⟩ := h₀ J (le_of_max_le_right hk) Q D E i e h₁ h₂ hχ hψ u v hu hul hv hs
  have hz : ((Q^2*v:ℕ):ℝ) ≤ K J := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
      (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hr := hc J (le_of_max_le_left hk) Q u v hv hz i e j l I _ hi
  rw [Nat.cast_mul,Nat.cast_pow] at hr
  exact hr

end QuadraticTwists.Arithmetic.StationaryPhase.Rank
