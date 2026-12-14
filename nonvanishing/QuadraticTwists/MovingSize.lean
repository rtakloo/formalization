import QuadraticTwists.MovingLower

/-! # Arbitrarily slowly growing losses in the size bound of §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Gaussian Typical
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (H : SquareTrace.External) (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Transfer.Ramanujan)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)

def sizeCut (k : ℕ) :=
  log (K (J k)) ^ (-(1/2:ℝ)) * exp (-h k * √(B (K (J k))))

def ceilingM (k : ℕ) := exp (B (K (J k))/2 + h k * √(B (K (J k)))/2)

include hw hh in
theorem size_product : Tendsto (fun k => sizeCut J h k * ceilingM J h k) atTop (𝓝 0) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (B_top.comp hw)
  have ht : Tendsto (fun k => h k * √(B (K (J k)))) atTop atTop := by
    simp only [sqrt_eq_rpow]
    exact hh.atTop_mul_atTop₀ hs
  refine (tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg
    (by norm_num : (-(1/2):ℝ)<0))).congr fun k => ?_
  simp only [Function.comp_apply,sizeCut,ceilingM,rpow_def_of_pos (log_pos (weight_gt (J k))),
    ← exp_add,B]
  congr 1
  ring

include E H ha hw hh in
theorem left_escape (ha₀ : a < 1/3) :
    Rare (law J hω) (fun k => univ.filter fun i =>
      sumAt (J k) P a i < -(h k * √(B (K (J k)))/4)) := by
  obtain ⟨C,hC,ht⟩ := prime_second J P E H.first.petersson H.hecke ha ha₀ hw
  have hu := (tendsto_const_nhds (x := 32*C)).div_atTop (hh.atTop_mul_atTop₀ hh)
  refine squeeze_zero' (Eventually.of_forall fun _ => Law.mass_nonneg _ _) ?_ hu
  filter_upwards [ht,hh.eventually (eventually_gt_atTop 0),
    (B_top.comp hw).eventually (eventually_gt_atTop 0),
    (mass_limit J H.first.petersson hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)]
    with k hk hl hb hm'
  change 0 < B (K (J k)) at hb
  let t := h k * √(B (K (J k)))/4
  have ht' : 0 < t := by unfold t; positivity
  refine (markov _ _ (fun i => sumAt (J k) P a i ^ 2) (fun _ => sq_nonneg _)
    (sq_pos_of_pos ht') ?_).trans ?_
  · intro i hi
    have hx : sumAt (J k) P a i < -t := (mem_filter.mp hi).2
    simpa only [neg_sq] using pow_le_pow_left₀ ht'.le (show t ≤ -sumAt (J k) P a i by linarith) 2
  have hv := (harmonic_average_le _ _ (hω k) hm'.le (fun i => sq_nonneg (sumAt (J k) P a i))).trans
    (mul_le_mul_of_nonneg_left hk (by norm_num))
  refine (div_le_div_of_nonneg_right hv (sq_nonneg t)).trans_eq ?_
  unfold t
  rw [div_pow,mul_pow,sq_sqrt hb.le]
  field_simp
  ring

include E H hp hd hm ha ha' hw hq D hh in
theorem size_smoothing (F : Active.Fourier) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    Smoothing J (law J hω) P a (sizeCut J h) := by
  refine ⟨taper_cost J P E H F hp hd hm ha ha' hw hs hq hω,?_⟩
  intro j
  refine ⟨ceilingM J h,size_product J hw h hh,?_⟩
  let X := coord J P a
  let μ := law J hω
  let V := fun k => (box (J k) P a).smooth j
  let A : Event (fun k => (J k).F.d) := fun k => univ.filter fun i => ceilingM J h k < |V k i|
  let L : Event (fun k => (J k).F.d) := fun k =>
    univ.filter fun i => sumAt (J k) P a i < -(h k * √(B (K (J k)))/4)
  have hc := control J P E H.first.petersson H.hecke ha (by linarith) hw hω
  have hl : Rare μ L := left_escape J P E H ha hw hω h hh (by linarith)
  have hx := (Coordinate.control_atypical hc).union hl
  have ht : Rare μ (fun k => A k \ (X.atypical k ∪ L k)) := by
    apply exp_ratio (σ := fun k => √(B (K (J k)))) (d := fun k => B (K (J k)))
      (a := fun k => (μ k).sq univ (X.weightedM V k)) hc.growth
      (moving_weighted J P E hp hd hm hw hq ha ha' hω D H.first.petersson H.hecke j)
      zero_lt_one (exp_pos (-2)) (fun k => Law.mass_nonneg _ _)
    filter_upwards [hc.degree,hh.eventually (eventually_ge_atTop 2)] with k hj hk
    apply markov _ _ (fun i => (X.weightedM V k i)^2) (fun _ => sq_nonneg _) (by positivity)
    intro i hi
    obtain ⟨ha₁,he⟩ := mem_sdiff.mp hi
    have hn : i ∉ X.atypical k := fun h => he (mem_union_left _ h)
    have hg : i ∉ L k := fun h => he (mem_union_right _ h)
    have hf := F_lower hj.1 (s := X.S k i) (le_of_not_gt fun h =>
      hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hb : -(h k * √(B (K (J k)))/4) ≤ X.S k i :=
      le_of_not_gt fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ho : ceilingM J h k < |V k i| := (mem_filter.mp ha₁).2
    have hu := mul_le_mul ho.le hf (exp_pos _).le (abs_nonneg _)
    rw [← sq_abs,Coordinate.weightedM,abs_mul,abs_of_nonneg (F_nonneg hj.2 _)]
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold ceilingM; positivity) hu 2)
    rw [ceilingM,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (sqrt_nonneg (B (K (J k))))]
  have result : Rare μ A := (hx.union ht).sub (Eventually.of_forall fun k i hi => by
    by_cases h : i ∈ X.atypical k ∪ L k
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact negligible_subset result (Eventually.of_forall fun k i hi => mem_filter.mpr ⟨mem_univ _,hi⟩)

end QuadraticTwists.Arithmetic.Joint.LogTilt
