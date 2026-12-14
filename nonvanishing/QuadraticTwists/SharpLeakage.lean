import QuadraticTwists.MollifierNorm
import QuadraticTwists.NormalizerGrowth

/-! # A weaker detection threshold from the sharp mollifier alone

Here the threshold is (log K)^(-3/2-ε). No estimate on a typical set
of forms or smoothed approximation of the mollifier enters the proof.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Instance TraceError Real Filter Topology Finset
open scoped Classical

/-- Cauchy on the entire probability space controls the omitted first
moment outside the detection event. -/
theorem sharp_leakage_bound (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
    (a : ℝ) (b : ℕ → ℝ) (k : ℕ) {d : ℝ} (hd : 0 < d)
    (hb : 0 ≤ b k) (hl : d ≤ (box (J k) P a).normalizer) :
    ((family J μ).leakage (event J μ b) (stat J μ P a) k)^2 ≤
      (b k/d)^2 * (μ k).sq univ (box (J k) P a).moll := by
  let B := box (J k) P a
  have h : |(family J μ).leakage (event J μ b) (stat J μ P a) k| ≤
      b k/d * ∑ i, (μ k).w i * |B.moll i| := by
    rw [Finset.mul_sum]
    unfold Moments.Family.leakage Moments.Family.mean
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    change |(μ k).w i * (if i ∈ event J μ b k then 0 else B.value i)| ≤ _
    rw [abs_mul,abs_of_nonneg ((μ k).nonneg i),mul_left_comm (b k/d)]
    apply mul_le_mul_of_nonneg_left _ ((μ k).nonneg i)
    split
    · rw [abs_zero]
      positivity
    rename_i hi
    have hy : ‖(J k).X.central i‖ < b k := lt_of_not_ge hi
    have hh : d ≤ 2*B.normalizer := by change d ≤ B.normalizer at hl; linarith
    rw [Box.value,abs_mul,abs_div,abs_of_pos (hd.trans_le hh),div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans hy.le)
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hh) (div_nonneg (abs_nonneg _) (hd.le.trans hh)) hb
  have hc := (μ k).abs_avg_sq univ B.moll
  rw [show (μ k).mass univ = 1 from (μ k).total,one_mul] at hc
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

/-- The harmonic law has mass one after dividing by the total weight.
Once that weight exceeds one half the quadratic cost at most doubles. -/
theorem tilted_second_bound (F : Population) (f : Fin F.d → ℝ)
    (hω : ∀ i, 0 < weight F i) (ht : 1/2 ≤ Transfer.total F 1) :
    (Transfer.tilted F 1 hω).sq univ f ≤ 2 * mean F (fun i => (f i)^2) := by
  let ν := Transfer.tilted F 1 hω
  have h : Transfer.total F 1 * ν.sq univ f = mean F (fun i => (f i)^2) := by
    unfold Law.sq ν mean
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Transfer.scaled,Transfer.raw_one]
  rw [← h,← mul_assoc]
  exact le_mul_of_one_le_left (ν.sq_nonneg' univ f) (by linarith)

theorem leakage_powers {x : ℝ} (hx : 0 < x) (ε C : ℝ) :
    (x ^ (-(3/2:ℝ)-ε)/x ^ (1-ε/2))^2 * (2 * (C*x^5)) = 2*C*x^(-ε) := by
  rw [← Real.rpow_sub hx,← Real.rpow_mul_natCast hx.le]
  rw [← Real.rpow_natCast x 5]
  push_cast
  rw [show ∀ a b : ℝ, a * (2 * (C*b)) = 2*C*(a*b) by intros; ring,
    ← Real.rpow_add hx]
  ring_nf

theorem sharp_leakage (J : ℕ → Instance) (E : PrimeEstimates) (H : Petersson.Inputs)
    (hh : SecondStart.Hecke) {a δ M ε : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (hd : 0 ≤ δ) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hω : ∀ k i, 0 < weight (J k).F i) :
    let μ := fun k => Transfer.tilted (J k).F 1 (hω k)
    Tendsto ((family J μ).leakage (event J μ (fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)))
      (stat J μ ∅ a)) atTop (𝓝 0) := by
  intro μ
  obtain ⟨C,_,hc⟩ := mollifier_norm J ha ha' H E hh hw
  have hl := lower_normalizer J E ha hd hm (t := ε/2) (by positivity) hw hq
  have hg := Transfer.fixed_gram J H hw 0 0
  have ht : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  have hr := (((tendsto_rpow_neg_atTop he).comp (Real.tendsto_log_atTop.comp hw)).const_mul
    (2*C)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hr
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hr
  filter_upwards [hc,hl,ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hck hlk htk
  let b := fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)
  let B := box (J k) ∅ a
  have hx := Real.log_pos (weight_gt (J k))
  have hn := (tilted_second_bound (J k).F B.moll (hω k) htk.le).trans
    (mul_le_mul_of_nonneg_left hck (by norm_num : (0:ℝ) ≤ 2))
  apply Real.abs_le_sqrt
  apply (sharp_leakage_bound J μ ∅ a b k (Real.rpow_pos_of_pos hx _) (by
    unfold b; positivity) hlk).trans
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq (leakage_powers hx ε C)

end QuadraticTwists.Arithmetic.Sieve
