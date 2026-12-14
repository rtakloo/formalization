import QuadraticTwists.ClippedMiss

/-! # Clipping with extra prescribed primes

The same finite prime set can contain both the primes of the clipping
polynomial and any fixed additional primes needed for the two twists.
The truncation index and the local prime set stay fixed as the weight
increases. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

/-- The clipped law tests only indices supported on the places of the
truncation. Vanishing against polynomials supported on any superset
therefore suffices. -/
theorem clip_center_on (J : ℕ → Instance) {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (_hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : Transfer.places j ⊆ P)
    (T : Inputs (fun k => (J k).F)) (H : SecondStart.Hecke) (D : Ramanujan)
    (Y : ∀ k, Fin (J k).F.d → ℝ)
    (hY : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i => (∑ s ∈ S, c s * eigen (J k).F i s) * Y k i))
        atTop (𝓝 0)) :
    Tendsto (fun k => (tilted (J k).F j (T.pos k)).avg (Y k)) atTop (𝓝 0) := by
  apply clip_limit J hj T H D Y hY
  intro S c hS
  refine hy S c fun s hs => ?_
  obtain ⟨hs', hpr⟩ := hS s hs
  exact ⟨hs', fun p hp hdiv => hsub (hpr p hp hdiv)⟩

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Projection Moments

/-- Individual centered discrepancies vanish at each admissible length
with the correction taken over the enlarged set of primes. -/
theorem clipped_moments_on (J : ℕ → Instance) {a δ M : ℝ} (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : Transfer.places j ⊆ P) (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Remainder J (fun k => Transfer.tilted (J k).F j (T.pos k)) P a := by
  let μ := fun k => Transfer.tilted (J k).F j (T.pos k)
  have h2 : LocalSquareMeans J P a := local_second J P E H F hp hd hm ha ha' hw hs hq
  obtain ⟨h₁,h₂⟩ := center_bounds J P ha hd hm H.first.petersson E hp hw hq T.pos h2
  constructor
  · have ht := Transfer.clip_center_on J hj P hp hsub T H.hecke D _ h₁
      (center_linear J P H.first H.hecke hp hm ha (by linarith) hw hs hq)
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    change (μ k).avg (fun i => (box (J k) P a).value i - 1) = _
    rw [centered_avg,Box.first_identity _ _ (valid _ _ ha),add_sub_cancel_left]
  · have ht := Transfer.clip_center_on J hj P hp hsub T H.hecke D _ h₂
      (center_square J P ha hd hm H.first.petersson E hp hw hq h2)
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    let B := box (J k) P a
    change (μ k).avg (fun i => (B.value i)^2 - expectationTwo B) = B.errorTwo (μ k)
    erw [centered_avg,B.second_identity (μ k) (valid _ _ ha),expectationTwo,add_sub_cancel_left]

/-- The projection length lies strictly below one third. A subpower
conductor therefore admits a positive margin. -/
theorem projection_remainder_on (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : Transfer.places j ⊆ P) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Remainder J (fun k => Transfer.tilted (J k).F j (T.pos k)) P θ := by
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J (show θ < 1/3 by norm_num [θ]) hq
  exact clipped_moments_on J E H F T D hj P hp hsub hd zero_lt_one (by norm_num [θ]) hδ hw hs hc

/-- The missed absolute moment for the strict size event tends to zero
for the same enlarged set of primes. -/
theorem clipped_miss_on (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : Transfer.places j ⊆ P) {ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Tendsto (fun k => (Transfer.tilted (J k).F j (T.pos k)).avg (fun i =>
      if log (K (J k)) ^ (-(1/2:ℝ)-ε) < ‖(J k).X.central i‖ then 0
      else |Joint.V (J k) P i|)) atTop (𝓝 0) := by
  let μ := fun k => Transfer.tilted (J k).F j (T.pos k)
  have ha : 0 < θ := by norm_num [θ]
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J (show θ < 1/3 by norm_num [θ]) hq
  have hraw := assemble J μ P E hp hd zero_lt_one ha hw hc
    (projection_remainder_on J E H F T D hj P hp hsub hw hs hq)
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
    simp only [event,Set.mem_setOf_eq,stat,Joint.V]
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact abs_nonneg _
    · exact (h₁ (hlt.trans_le h₃)).elim
    · exact le_rfl

end QuadraticTwists.Arithmetic.Sieve
