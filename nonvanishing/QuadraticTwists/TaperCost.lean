import QuadraticTwists.BoundaryEstimate

/-! # The cost of smoothing, equation (10.8) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Filter Topology Finset Instance Moments

/-- The constants here precede the choice of taper. The bound is for the
Petersson sum before division by the total harmonic mass. -/
theorem taper_cost_raw (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ k in atTop,
      let B := box (J k) P a
      mean (J k).F (fun i => (B.value i - central (J k) i * B.smooth j i)^2) ≤
        C / ((j:ℝ)+1) := by
  have hi : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  obtain ⟨S,γ,G,_,hS,hγ,he,hc⟩ := local_expansion P hp hi H.hecke
  let L : ℝ := 1 + ∑ s ∈ S, (s:ℝ)
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hm' (s : ℕ) (h : s ∈ S) : LocalIndex P s ∧ (s:ℝ) ≤ L :=
    ⟨hS _ h,(single_le_sum (f := fun n : ℕ => (n:ℝ)) (fun _ _ => by positivity) h).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  have hC := constant_ratio J hd hm hw hq
  have hsize := (normalizers J P E hp hd hm ha hw hq).1.abs
  rw [abs_of_pos (by positivity : 0 < 1/a)] at hsize
  have hlog := (log_vanish J P S γ E hp ha hd hm hγ hw hq).abs
  rw [abs_zero] at hlog
  let D := (δ+3+3*a)*(1/a+1) + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*2+1,by positivity,?_⟩
  intro j
  let B := fun k => box (J k) P a
  have hx (k : ℕ) : 1 < (B k).X := Real.one_lt_rpow (weight_gt _) ha
  have hrem := (profile_insertion_normalized J P H F hd hm ha ha' hw hs hq
    (fun k => boundaryProfile (B k) j) (fun k => boundary_onBox _ _ (hx k))
    hl S γ hγ).abs
  rw [abs_zero] at hrem
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hb := boundary_ratio J P E hp hd hm ha hw hq j
  filter_upwards [hC,hsize.eventually_lt_const (show 1/a < 1/a+1 by linarith),
    hlog.eventually_lt_const zero_lt_one,
    hb.eventually_lt_const (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hj),
    hrem.eventually_lt_const (one_div_pos.mpr hj)] with k hk hk' hlg hbk hr
  have h₁ := he (J k)
  simp only [eigen_one,one_mul] at h₁
  have h₂ := hc (J k)
  rw [if_pos rfl] at h₂
  have heq := boundary_mean (J k) P ha j H.hecke S (γ (J k)) hm' h₁ h₂
  refine heq.trans ?_
  rw [show (D*2+1) / ((j:ℝ)+1) = D * (2 / ((j:ℝ)+1)) + 1/((j:ℝ)+1) by ring]
  apply add_le_add _ hr.le
  apply le_trans (mul_le_mul_of_nonneg_left hbk.le (by positivity))
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul (add_le_add_right hk _) hk'.le (abs_nonneg _) (by positivity)) hlg.le)
    (by positivity)

/-- The cost in the normalized probability law, with an explicit
vanishing sequence of bounds. -/
theorem taper_cost (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hω : ∀ k i, 0 < weight (J k).F i) :
    let μ := fun k => Transfer.tilted (J k).F 1 (hω k)
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, ∀ᶠ k in atTop,
      (family J μ).second (fun t i => stat J μ P a t i - smoothV J μ P a j t i) k ≤ e j := by
  intro μ
  obtain ⟨C,hC,h⟩ := taper_cost_raw J P E H F hp hd hm ha ha' hw hs hq
  refine ⟨fun j => 2*(C / ((j:ℝ)+1)),?_,?_⟩
  · have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using ((tendsto_const_nhds (x := C)).div_atTop ht).const_mul 2
  intro j
  have hg := Transfer.fixed_gram J H.first.petersson hw 0 0
  have ht : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  filter_upwards [h j,ht.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with k hk ht
  let B := box (J k) P a
  let f := fun i => (B.value i - central (J k) i * B.smooth j i)^2
  have he : mean (J k).F f = Transfer.total (J k).F 1 * (μ k).avg f := by
    unfold mean Law.avg μ
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,Transfer.scaled,Transfer.raw_one]
  change (μ k).avg f ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2))
  erw [he,← mul_assoc]
  exact le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg ((μ k).nonneg i) (sq_nonneg _))
    (by linarith)

end QuadraticTwists.Arithmetic.Sieve
