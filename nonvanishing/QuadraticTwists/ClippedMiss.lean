import QuadraticTwists.SingleDensity
import QuadraticTwists.PairMoments
import QuadraticTwists.AbsoluteLeakage

/-! # Absolute first moment missed by the strict size event

Use harmonic smoothing at half the requested margin. The resulting
non-strict size event lies inside the strict event for all large weights.
This handles equality at the threshold without a distributional assumption.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Projection Moments

/-- For the projection length and any fixed positive truncation, the
averaged absolute value of V on the failed size event tends to zero. -/
theorem clipped_miss (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {j : ℕ} (hj : 0 < j) {ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Tendsto (fun k => (Transfer.tilted (J k).F j (T.pos k)).avg (fun i =>
      if log (K (J k)) ^ (-(1/2:ℝ)-ε) < ‖(J k).X.central i‖ then 0
      else |Joint.V (J k) (Transfer.places j) i|)) atTop (𝓝 0) := by
  let μ := fun k => Transfer.tilted (J k).F j (T.pos k)
  let P := Transfer.places j
  have hp := Transfer.places_prime j
  have ha : 0 < θ := by norm_num [θ]
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J (show θ < 1/3 by norm_num [θ]) hq
  have hraw := assemble J μ P E hp hd zero_lt_one ha hw hc
    (projection_remainder J E H F T D hj hw hs hq)
  obtain ⟨U,hu,hU⟩ := conductor J zero_lt_one hw hc
  obtain ⟨Q,hQ,hb⟩ := upper_square J μ P ha hraw hu hU
  obtain ⟨B,hB,hdom⟩ := clip_domination J H.hecke D T hj
  have hsm := smoothing_of_domination J _ μ P hB hdom
    (harmonic_smoothing J P E H F D hp T.pos hd zero_lt_one ha hδ (half_pos he) hw hs hc)
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_
    (absolute_leakage_limit J μ P hsm hQ hb)
  · unfold Law.avg
    exact sum_nonneg fun i _ => mul_nonneg ((μ k).nonneg i) (by dsimp only; split <;> simp)
  · filter_upwards [(Real.tendsto_log_atTop.comp hw).eventually (eventually_gt_atTop 1)]
      with k hk
    have hlt : log (K (J k)) ^ (-(1/2:ℝ)-ε) < log (K (J k)) ^ (-(1/2:ℝ)-ε/2) :=
      Real.rpow_lt_rpow_of_exponent_lt hk (by linarith)
    unfold Law.avg Family.leakage Family.mean
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((μ k).nonneg i)
    simp only [event,Set.mem_setOf_eq,stat,Joint.V,P]
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact abs_nonneg _
    · exact (h₁ (hlt.trans_le h₃)).elim
    · exact le_rfl

end QuadraticTwists.Arithmetic.Sieve
