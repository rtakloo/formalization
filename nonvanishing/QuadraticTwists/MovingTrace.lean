import QuadraticTwists.MovingTest
import QuadraticTwists.QuadraticWick

/-! # Uniform square-trace remainder with two moving short rows (§18) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open LinearGaussian WalkTrace Aggregate Sieve.MixedTransport

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
    (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier)
    {y : ℕ → ℕ → ℝ} (hy' : ∀ k p, |y k p| = |movingRow J k p|) (i j : ℕ)

def shifted (a : ℝ) (y : ℕ → ℕ → ℝ) (k : ℕ) :=
  insertPair (shortSet J P a k) (movingRow J k) (y k) i j

include hd hm hw hq ha ha' hsig H F hy'

omit ha' in
theorem shifted_error {L t : ℝ} (hl : 1 ≤ L) (ht : 0 < t) (hat : a+t < (1-2*δ)/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      Aggregate.weighted (Cost.radius L a (K (J k)))
        (shifted J P i j a y k (squareError (J k))) ≤
          C * K (J k)^(-(1/3:ℝ) + δ*(2/3) + a + 3*t) := by
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨W,K₀,hW,he⟩ := TraceBounds.equation_2_1
    (Cost.margin_pos (by positivity) hat) ht H F
  refine ⟨4^(i+j)*W*M^(2/3:ℝ)*√L,by positivity,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (Cost.ranges hm hl hd (by positivity) hat),
    short_lengths J hw ht (i+j),hq,hsig,
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk hr hy hqk hsk hb
  have hh := weight_gt (J k)
  have hpos := zero_lt_one.trans hh
  obtain ⟨hr₁,_,_,hr₂,hr₃⟩ := hr _ (conductor_ge (J k).D) hqk
  have hv := he _ hk _ ⟨hsk,hr₁,hr₂,hr₃⟩
  have hY := zero_lt_one.trans_le hy.1
  have hc := radius_le i j (θ := a) hh.le hl ht hy.2.2.1
  have hwt := (weighted_mono (squareError (J k)) hc).trans hv
  have hr' : 0 ≤ Cost.radius L a (K (J k)) := by unfold Cost.radius; positivity
  have hs : shortSet J P a k ⊆ primes (Y (K (J k))) := fun p h =>
    Typical.ProductRule.prime_mem (Typical.Compare.small_mem h).1 (mem_filter.mp h).2
  have hx (p) (_ : p ∈ shortSet J P a k) : |movingRow J k p| ≤ 1/√(p:ℝ) :=
    (scale_bound _ _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  refine (pair_weight _ hr' hy.1 hs hx (b := y k) (by simpa only [hy'] using hx) i j).trans ?_
  rw [mul_pow]
  have hhq := rpow_le_rpow (Nat.cast_nonneg _) hqk (by norm_num : (0:ℝ) ≤ 2/3)
  have hv' := hwt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhq
    (by positivity : 0 ≤ W*K (J k)^(-(1/3:ℝ)+t))) (sqrt_nonneg _))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity : 0 ≤ (4:ℝ)^(i+j)))
    hv' (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
  rw [Cost.radius,sqrt_mul hl'.le,sqrt_sq (by positivity),Real.mul_rpow hm.le (by positivity),
    ← Real.rpow_mul hpos.le]
  have hpow : K (J k)^(-(1/3:ℝ) + δ*(2/3) + a + 3*t) =
      K (J k)^t * K (J k)^(-(1/3:ℝ)+t) * K (J k)^(δ*(2/3:ℝ)) * K (J k)^(a+t) := by
    rw [← rpow_add hpos,← rpow_add hpos,← rpow_add hpos]
    ring_nf
  rw [hpow]
  ring

theorem shifted_vanish {L : ℝ}
    (S : Finset ℕ) (γ : ℕ → ℕ → ℝ) (hL : 1 ≤ L)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ L)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    : Tendsto (fun k => form (box (J k) P a) (box (J k) P a) S (γ k)
        (shifted J P i j a y k (squareError (J k)))) atTop (𝓝 0) := by
  let t := ((1-2*δ)/3-a)/8
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨C,hC,hc⟩ := shifted_error J P hd hm hw hq ha hsig H F hy' i j hL ht
    (by unfold t; linarith)
  obtain ⟨M,hM,hm⟩ := sharp_growth ha ht
  obtain ⟨D,hD,hd⟩ := Cost.divisorBound _ ht
  obtain ⟨G,hG,hg⟩ := hg
  let V := ∑ s ∈ S, G * √(s:ℝ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hz := Cost.zeta_nonneg t
  let W := M^2 * D * Cost.zetaBound t * V * C
  have hl := ((tendsto_rpow_neg_atTop ht).comp hw).const_mul W
  rw [mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  have hf := Cost.ranges zero_lt_one hL (le_refl (0:ℝ)) ha (by linarith)
  filter_upwards [hc,hw.eventually hf] with k he' hk
  obtain ⟨_,hr,hx,_,_⟩ := hk 1 le_rfl (by simp)
  let A := box (J k) P a
  let A' := box (J k) P a
  have hxx : A.X = A'.X := by rfl
  have hpos := zero_lt_one.trans (weight_gt (J k))
  have hX : 0 < A.X := zero_lt_one.trans_le (valid _ _ ha)
  have hy : ∀ n, |sharpSeq A' n| ≤ M*K (J k)^t := by
    exact sharpSeq_bound _ (hm _ P)
  have hsum : ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ V :=
    sum_le_sum fun s h => mul_le_mul_of_nonneg_right (hg k s h) (sqrt_nonneg _)
  let U := (M*K (J k)^t)^2 * (D*K (J k)^t) * (K (J k)^t*Cost.zetaBound t) * V
  have hU : 0 ≤ U := by unfold U; positivity
  have hbound (r : ℕ) (h : r ∈ indices (L*A.X^2)) :
      |Cost.grouped S (γ k) (sharpSeq A) (sharpSeq A') A.X r| ≤ U / √(r:ℝ) := by
    have hL' := zero_lt_one.trans_le hL
    have hrk : (r:ℝ) ≤ K (J k) := (le_index h (by positivity)).trans hr
    exact Cost.grouped_bound ht hD hd (mem_Icc.mp h).1 hrk hX hx (by positivity)
      (sharpSeq_bound A (hm _ P)) hy hsum
  rw [Real.norm_eq_abs,regroup_form A A' S (γ k) (shifted J P i j a y k (squareError (J k))) hxx hX hs]
  refine (insertion hbound).trans ((mul_le_mul_of_nonneg_left he' hU).trans_eq ?_)
  change U * _ = W * K (J k)^(-t)
  have hpow : K (J k)^(-t) = (K (J k)^t)^4 * K (J k)^(-(1/3:ℝ)+δ*(2/3)+a+3*t) := by
    rw [← rpow_mul_natCast hpos.le,← rpow_add hpos]
    unfold t; push_cast; ring_nf
  rw [hpow]
  unfold U W
  ring


end QuadraticTwists.Arithmetic.Joint.LogTilt
