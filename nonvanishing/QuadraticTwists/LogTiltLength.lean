import QuadraticTwists.ShortGaussian
import QuadraticTwists.SingleDensity

/-! # The varying tilt degree and prime cutoff in §17 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical

def root (k : ℝ) := B k ^ (1/4:ℝ)
def degree (k : ℝ) := 2 * ⌈B k ^ 2⌉₊

theorem degree_bounds (k : ℝ) (hb : 2 ≤ B k) :
    0 < degree k ∧ Even (degree k) ∧ 4*B k ≤ (degree k:ℝ) ∧
    2*B k^2 ≤ (degree k:ℝ) ∧ (degree k:ℝ) ≤ 2*(B k^2+1) := by
  have h := Nat.le_ceil (B k ^ 2)
  have h' := Nat.ceil_lt_add_one (sq_nonneg (B k))
  unfold degree
  refine ⟨Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (by nlinarith)),even_two_mul _,?_⟩
  push_cast
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem degree_small : Tendsto (fun k => (degree k:ℝ) * rate k) atTop (𝓝 0) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp B_top
  have hu := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 1 zero_lt_one).comp ht).add rate_zero
  have hv := hu.const_mul 2
  rw [add_zero,mul_zero] at hv
  apply squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) _ hv
  filter_upwards [B_top.eventually (eventually_ge_atTop 2)] with k hk
  refine (mul_le_mul_of_nonneg_right (degree_bounds k hk).2.2.2.2 (exp_pos _).le).trans_eq ?_
  change 2*(B k^2+1)*rate k = 2*(root k ^ (8:ℝ)*exp (-1*root k) + rate k)
  have he : root k ^ (8:ℝ) = B k ^ 2 := by
    unfold root
    rw [← Real.rpow_mul (by linarith : 0 ≤ B k)]
    norm_num
  rw [he,neg_one_mul]
  unfold rate root
  ring

theorem lengths {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) :
    ∀ᶠ k in atTop, 2 ≤ k ∧ 2 ≤ B k ∧ 2 ≤ Y k ∧ Y k ≤ k^a ∧
      Y k ^ 2 ≤ k ∧ (k^a)^2 * Y k ^ (2*degree k) ≤ k := by
  filter_upwards [eventually_ge_atTop (2:ℝ), B_top.eventually (eventually_ge_atTop 2),
    Y_top.eventually (eventually_ge_atTop 2),rate_zero.eventually_lt_const ha,
    degree_small.eventually_lt_const (show (0:ℝ) < 1/2-a by linarith)] with k hk hb hy hr hd
  have hp : 0 < k := by linarith
  have hl : 1 ≤ k := by linarith
  refine ⟨hk,hb,hy,rpow_le_rpow_of_exponent_le hl hr.le,?_,?_⟩
  · rw [Y,← rpow_mul_natCast hp.le]
    apply rpow_le_self_of_one_le hl
    push_cast; linarith
  · rw [Y,← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_add hp]
    apply rpow_le_self_of_one_le hl
    push_cast; linarith

theorem reciprocal_bounds (E : PrimeEstimates) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Sieve.Box), 2 ≤ K A.J → 2 ≤ Y (K A.J) →
      Y (K A.J) ≤ K A.J → A.X ≤ K A.J →
      (∑ p ∈ A.support, 1/(p:ℝ)) ≤ B (K A.J)+C ∧
      (∑ p ∈ A.support \ small A (Y (K A.J)), 1/(p:ℝ)) ≤ root (K A.J)+2*C := by
  obtain ⟨C,hC,h⟩ := reciprocals E
  refine ⟨C,hC,?_⟩
  intro A hk hy hc hx
  let k := K A.J
  have hp : A.support ⊆ primes k := sdiff_subset.trans (primes_subset hx)
  have hs : A.support \ small A (Y k) ⊆ primes k \ primes (Y k) := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hp hm, fun hu => hn (mem_filter.mpr ⟨hm,(PrimeSum.prime_bounds hu).2⟩)⟩
  have ht := (abs_le.mp (h k hk)).2
  constructor
  · exact (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)).trans (by unfold B k; linarith)
  · apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    rw [sum_sdiff_eq_sub (primes_subset hc)]
    have hu := (abs_le.mp (h (Y k) hy)).1
    have hl : 1 < k := weight_gt _
    rw [Y,log_rpow (zero_lt_one.trans hl),log_mul (show rate k ≠ 0 from (exp_pos _).ne')
      (log_pos hl).ne',rate,log_exp] at hu
    change _ ≤ root k + _
    unfold root
    linarith! only [ht,hu]

end QuadraticTwists.Arithmetic.Joint.LogTilt
