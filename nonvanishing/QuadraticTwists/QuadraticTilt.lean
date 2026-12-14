import QuadraticTwists.Linear

/-! # Normalizing the second mollified moment in §10

The main term is allowed to vary with the conductor. Its product with
any scalar sequence tending to zero still tends to zero, so passage to
the probability law does not require a limiting conductor exponent.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Finset Filter Topology

theorem quadratic_main_vanish (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => let B := box (J k) P a
      r k * (B.sizeRatio * (B.C / log (K (J k))) + B.logRatio)) atTop (𝓝 0) := by
  obtain ⟨hsize,hlog⟩ := normalizers J P E hp hd hm ha hw hq
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have h := hr.abs.mul ((hsize.mul hU).add hlog)
  rw [abs_zero,zero_mul] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [hu,hsize.eventually_const_lt (by positivity : (0:ℝ) < 1/a),
    hlog.eventually_const_lt zero_lt_one] with k hku hs hl
  let B := box (J k) P a
  have hC : 0 ≤ B.C / log (K (J k)) := by
    apply div_nonneg _ (Real.log_pos (weight_gt _)).le
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (weight_gt _).le (conductor_ge _))
  have hmain : 0 ≤ B.sizeRatio * (B.C / log (K (J k))) + B.logRatio :=
    add_nonneg (mul_nonneg hs.le hC) hl.le
  change |r k * (B.sizeRatio * (B.C / log (K (J k))) + B.logRatio)| ≤ _
  rw [abs_mul,abs_of_nonneg hmain]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hku hs.le) le_rfl) (abs_nonneg _)

/-- Convert the unnormalized second moment asymptotic to the normalized
discrepancy. The total harmonic mass comes from the (1,1) trace. -/
theorem quadratic_limit (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hω : ∀ k i, 0 < weight (J k).F i)
    (h : Tendsto (fun k => let B := box (J k) P a
      mean (J k).F (fun i => (B.value i)^2) -
        (B.sizeRatio * (B.C / log (K (J k))) + B.logRatio)) atTop (𝓝 0)) :
    Tendsto (fun k => (box (J k) P a).errorTwo (Transfer.tilted (J k).F 1 (hω k)))
      atTop (𝓝 0) := by
  have hg := Transfer.fixed_gram J H hw 0 0
  have ht : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  have hr := ht.sub_const 1
  rw [sub_self] at hr
  have hcorr := quadratic_main_vanish J P ha hd hm E hp hw hq hr
  have hh := (h.sub hcorr).div ht one_ne_zero
  rw [sub_self,zero_div] at hh
  apply hh.congr'
  filter_upwards [ht.eventually_const_lt zero_lt_one] with k hk
  let B := box (J k) P a
  let ν := Transfer.tilted (J k).F 1 (hω k)
  let L := B.sizeRatio * (B.C / log (K (J k))) + B.logRatio
  let f := fun i => B.value i ^ 2
  have hscale : mean (J k).F f = Transfer.total (J k).F 1 * ν.avg f := by
    unfold mean Law.avg ν
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Transfer.scaled,Transfer.raw_one]
  have hmain : ν.avg f = L + B.errorTwo ν := B.second_identity ν (valid _ _ ha)
  change (mean (J k).F f - L - (Transfer.total (J k).F 1 - 1)*L) /
    Transfer.total (J k).F 1 = B.errorTwo ν
  rw [hscale,hmain,div_eq_iff hk.ne']
  ring

end QuadraticTwists.Arithmetic.Sieve
