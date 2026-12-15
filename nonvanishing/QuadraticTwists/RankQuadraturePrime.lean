import QuadraticTwists.RankQuadratureNodes

/-! # Uniform discrepancy of the prime measure in §21 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Real Filter Topology Squarefree Finset

theorem shift_cost {p : ℕ} (hp : p.Prime) :
    0 ≤ log p / ((p:ℝ)-1) - PrimeSum.a p ∧
    log p / ((p:ℝ)-1) - PrimeSum.a p ≤ 16 * Aggregate.decay p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp' := zero_lt_one.trans h
  have hq := sub_pos.mpr h
  have hl := Real.log_nonneg h.le
  rw [PrimeSum.a,show log p / ((p:ℝ)-1) - log p / p = log p / ((p:ℝ)*(p-1)) by
    field_simp; ring]
  exact ⟨by positivity,(div_le_div_of_nonneg_right (show log p ≤ 2 + 3*log p by linarith)
    (by positivity)).trans (HarmonicBox.cost_bound hp)⟩

theorem prime_error (I : Instance) (P : Finset ℕ) {m X : ℝ} (hm : PrimeSum.Mertens m)
    (hx : 1 ≤ X) :
    |(∑ p ∈ primes X \ forbidden I P, log p / ((p:ℝ)-1)) - log X| ≤
      (2*m+2+16*Aggregate.Z) * Harmonic.ℒ (budget I P) := by
  let S := primes X \ forbidden I P
  let A := ∑ p ∈ S, PrimeSum.a p
  have hs : S ⊆ primes X := sdiff_subset
  have he : PrimeSum.excluded S X + A = PrimeSum.A X := sum_sdiff hs
  have ho : primes X \ S ⊆ forbidden I P := by
    intro p h
    exact by_contra fun hn => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,hn⟩)
  have hl : PrimeSum.logQ S X ≤ budget I P := by
    apply le_trans _ (budget_bound I P)
    exact sum_le_sum_of_subset_of_nonneg ho fun _ _ _ => Real.log_natCast_nonneg _
  have hu : 0 ≤ PrimeSum.logQ S X := localLog_nonneg _
  have hb := budget_one I P
  have hb' := zero_lt_one.trans_le hb
  have hlog := log_le_log (show 0 < 1+PrimeSum.logQ S X by positivity)
    (show 1+PrimeSum.logQ S X ≤ 2*budget I P by linarith)
  rw [log_mul (by norm_num) hb'.ne'] at hlog
  have hh := PrimeSum.exclusion_cost hm S X
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ht : 0 ≤ PrimeSum.excluded S X :=
    sum_nonneg fun p hp => (PrimeSum.a_bounds (mem_sdiff.mp hp).1).1
  have hv : 0 ≤ (∑ p ∈ S, log p / ((p:ℝ)-1)) - A := by
    unfold A
    rw [← sum_sub_distrib]
    exact sum_nonneg fun p hp => (shift_cost (mem_filter.mp (hs hp)).2).1
  have hw : (∑ p ∈ S, log p / ((p:ℝ)-1)) - A ≤ 16*Aggregate.Z := by
    unfold A
    rw [← sum_sub_distrib]
    apply le_trans (sum_le_sum fun p hp => (shift_cost (mem_filter.mp (hs hp)).2).2)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Aggregate.decay_sum _) (by norm_num)
  have hz := Aggregate.Z_nonneg
  have hL := Real.log_nonneg hb
  have hm' := hm.1
  have hl' : 2*m+2+16*Aggregate.Z + log (budget I P) ≤
      (2*m+2+16*Aggregate.Z) * Harmonic.ℒ (budget I P) := by
    unfold Harmonic.ℒ
    nlinarith [mul_nonneg hm' hL,mul_nonneg hz hL]
  apply le_trans _ hl'
  obtain ⟨h₂,h₃⟩ := abs_le.mp (hm.2 X hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem prime_discrepancy (I : Instance) (P : Finset ℕ) {m a t : ℝ}
    (hm : PrimeSum.Mertens m) (ht : t ∈ Set.Icc 0 a) :
    |(primeAtoms (boxAt I P a)).cdf t - t| ≤
      (2*m+2+16*Aggregate.Z) * Harmonic.ℒ (budget I P) / T I := by
  have h := prime_error I P hm (prefix_range I P ht).1
  rw [log_exp] at h
  have hp := T_positive I
  rw [prime_prefix _ _ ht,div_sub' hp.ne',mul_comm (T I) t,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
