import QuadraticTwists.RankSaddleMellin
import QuadraticTwists.RankStationWeight
import QuadraticTwists.RankEntry
import QuadraticTwists.ScaledTransfer

/-! # A single Mellin estimate for the differentiated leading terms

The §6 transfer with the differentiated density: the cost is the same
logarithmic factor, times the two caps of the differentiated kernel.
-/
noncomputable section
namespace QuadraticTwists.Scaled.Rank
open Arithmetic Arithmetic.MellinBounds Arithmetic.Sieve Poisson SaddleMellin
open SaddleSum Aggregate Real Finset MeasureTheory
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DiffTrace (cap)

variable {Q : ℕ} {R X : ℝ}

/-- **The differentiated transfer.** -/
theorem transfer (hs : DiffTrace.GaussianShift) (J : Instance) (j l : ℕ)
    (i e : Period Q (Gauss.data J.D))
    (hr : 1 ≤ R) (hz : (Q:ℝ)^2*R ≤ K J) (hk : 1 < log (K J))
    (hT : 1 ≤ T J) (hline : 1/T J ≤ 1/log (K J))
    {β : ℕ → ℝ} (hb : ∀ r, |β r| ≤ 1) (hX : 0 ≤ X)
    (ht : ∀ (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖h c d‖ ≤ 1) →
      (∀ u ∈ indices R, ∀ v ∈ indices (R/u), ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) →
      ‖∑ u ∈ indices R, ∑ v ∈ indices (R/u), γ u v * contract (K J) i e v f h‖ ≤ X) :
    |Hyperbola.pairSum R β (RankHyperbola.entry J (StationWeight.Rank.rankMain J j l i e))| ≤
      cap j * cap l * (SaddleMellin.constant * (1+log (log (K J)))^2) * X := by
  set S := (indices R).sigma (fun u => indices (R/u)) with hS
  have h₁ : ell J ≤ K J - 1 := by
    have he : 1 ≤ ell J := by unfold ell; exact_mod_cast J.F.weight_pos
    linarith [twice_ell J]
  have hν : (0:ℝ) < K J - 1 := by linarith [ell_pos J]
  have hq : J.D.q ≤ Q := (Nat.le_mul_of_pos_left _ i.pos).trans_eq i.exact_period.symm
  have hq0 : 0 < Q := lt_of_lt_of_le J.D.positive hq
  have hh : (0:ℝ) < 1/log (K J) := one_div_pos.mpr (zero_lt_one.trans hk)
  have hu (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : 0 < m.1 := (mem_Icc.mp (mem_sigma.mp h).1).1
  have hv (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : ((Q^2*m.2:ℕ):ℝ) ≤ K J := by
    have hhh : (1:ℝ) ≤ m.1 := by exact_mod_cast hu m h
    have hp := zero_lt_one.trans_le hhh
    have hR := zero_lt_one.trans_le hr
    have hm := le_index (mem_sigma.mp h).2 (by positivity)
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left
      (hm.trans (div_le_self hR.le hhh)) (sq_nonneg _)).trans hz
  have hint : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*m.2),
      Integrable (fun r => SaddleMellin.Rank.scalarDensity J j l (K J) Q r *
        weightFactor (K J) r m.1 (Q^2*m.2) p) := by
    intro m hm p hp
    simp_rw [SaddleMellin.Rank.exact_factorization]
    exact SaddleMellin.Rank.product_integrable J hν hq0 (mem_candidates.mp hp)
      (hu m hm) hh hT hline
  have hsep : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*m.2),
      SaddleGeometry.Rank.weights J j l (K J-1) m.1 Q (Q^2*m.2) p =
        ∫ r, SaddleMellin.Rank.scalarDensity J j l (K J) Q r *
          weightFactor (K J) r m.1 (Q^2*m.2) p := by
    intro m hm p hp
    rw [SaddleMellin.Rank.separation hs J hν hq0 (mem_candidates.mp hp) (hu m hm) hh]
    simp_rw [SaddleMellin.Rank.exact_factorization]
  unfold Hyperbola.pairSum RankHyperbola.entry
  simp_rw [← dual_eq,← Complex.re_sum]
  rw [Finset.sum_sigma']
  refine (Complex.abs_re_le_norm _).trans
    (gen_uniform (W := fun u v p => SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) p)
      hk i e (SaddleMellin.Rank.common_integrable J j l Q hk hT hline)
      (SaddleMellin.Rank.common_mass J j l hk h₁ hq hT hline)
      S Sigma.fst Sigma.snd hint hsep
      (fun m => dualCoeff β J.D.value (Hyperbola.phase J) m.1 m.2) hu hv hX ?_)
  intro f h γ hf hh' hγ
  have hχ : ∀ u, ‖J.D.value u‖ ≤ 1 := fun u => J.D.χ.norm_le_one _
  have hω : ‖Hyperbola.phase J‖ = 1 := by simp [Hyperbola.phase]
  have hdual := ht f h (fun u v => γ ⟨u,v⟩) hf hh' (fun u hu v hv =>
    (hγ ⟨u,v⟩ (mem_sigma.mpr ⟨hu,hv⟩)).trans (dual_norm hb hχ hω u v))
  rw [Finset.sum_sigma'] at hdual
  exact hdual

end QuadraticTwists.Scaled.Rank
