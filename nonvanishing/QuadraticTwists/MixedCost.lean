import QuadraticTwists.SharpLimits

/-! # The sharp insertion error for two distinct fixed twists

Regroup the two different sharp sequences by the Hecke output. The
fixed period of the twists allows the full range of (2.4) once the weight
is large enough. The error vanishes even before normalizing the mollifiers.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Filter Topology Real Aggregate

def mixedCorrection (R : Pair) (P : Finset ℕ) (a : ℝ)
    (S : Finset ℕ) (γ : ℕ → ℝ) (L : ℝ) :=
  ∑ s ∈ S, γ s * ∑ r ∈ indices (L * (K (Joint.first R)^a)^2),
    Cost.rawCoeff (sharpSeq (box (Joint.first R) P a))
      (sharpSeq (box (Joint.second R) P a)) (K (Joint.first R)^a) s r * mixedError R r

theorem mixedCorrection_eq (R : Pair) (P : Finset ℕ) (a : ℝ)
    (S : Finset ℕ) (γ : ℕ → ℝ) (L : ℝ) :
    mixedCorrection R P a S γ L =
      ∑ r ∈ indices (Cost.radius L a (K (Joint.first R))),
        Cost.grouped S γ (sharpSeq (box (Joint.first R) P a))
          (sharpSeq (box (Joint.second R) P a)) (K (Joint.first R)^a) r * mixedError R r := by
  simp only [mixedCorrection,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hr' : 0 < r := (mem_Icc.mp hr).1
  rw [Cost.grouped,Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Cost.regroup (X := K (Joint.first R)^a) hr' (sharpSeq_support (box (Joint.first R) P a))
    (sharpSeq_support (box (Joint.second R) P a)),mul_assoc]

theorem mixed_insertion_bound (R : Pair) (P : Finset ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    {a t D L M G W : ℝ} (ht : 0 < t) (hD : 0 < D)
    (hd : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hL : 1 ≤ L) (hM : 0 < M) (hG : 0 ≤ G)
    (hx : ∀ n, |sharpSeq (box (Joint.first R) P a) n| ≤ M*K (Joint.first R)^t)
    (hy : ∀ n, |sharpSeq (box (Joint.second R) P a) n| ≤ M*K (Joint.first R)^t)
    (hg : ∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G)
    (hr : Cost.radius L a (K (Joint.first R)) ≤ K (Joint.first R))
    (hxk : K (Joint.first R) ^ a ≤ K (Joint.first R))
    (he : Aggregate.weighted (Cost.radius L a (K (Joint.first R))) (mixedError R) ≤
      W*K (Joint.first R)^(-(1/3:ℝ)+t) * √(Cost.radius L a (K (Joint.first R)))) :
    |mixedCorrection R P a S γ L| ≤
      (M^2 * D * Cost.zetaBound t * G * W * √L) *
      K (Joint.first R) ^ (-(1/3:ℝ)+5*t+a) := by
  let k := K (Joint.first R)
  have hk : 0 < k := zero_lt_one.trans (weight_gt _)
  have hz := Cost.zeta_nonneg t
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let Y := (M*k^t)^2 * (D*k^t) * (k^t*Cost.zetaBound t) * G
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hb : ∀ r ∈ indices (Cost.radius L a k),
      |Cost.grouped S γ (sharpSeq (box (Joint.first R) P a))
        (sharpSeq (box (Joint.second R) P a)) (k ^ a) r| ≤ Y / √(r:ℝ) := by
    intro r hi
    have hp : 0 < r := (mem_Icc.mp hi).1
    have hl : (r:ℝ) ≤ k := (le_index hi (by unfold Cost.radius; positivity)).trans hr
    exact Cost.grouped_bound ht hD hd hp hl (by positivity) hxk (by positivity) hx hy hg
  rw [mixedCorrection_eq]
  refine (insertion hb).trans ((mul_le_mul_of_nonneg_left he hY).trans_eq ?_)
  have heq : k ^ (-(1/3:ℝ)+5*t+a) = k ^ (-(1/3:ℝ)+t) * (k ^ t)^4 * k^a := by
    rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk, ← Real.rpow_add hk]
    push_cast
    ring_nf
  unfold Cost.radius Y
  rw [Real.sqrt_mul hL'.le,Real.sqrt_sq (Real.rpow_nonneg hk.le _),heq]
  unfold k
  ring

variable (R : ℕ → Pair) (P : Finset ℕ) (H : MixedReduction.External) (F : Active.Fourier)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (Joint.first (R k))) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    {L : ℝ} (hL : 1 ≤ L)
include H F ha ha' hw h₁ h₂ hL

/-- The local coefficients may vary with the weight if their weighted
absolute sums are eventually bounded. The trace constant depends on
the two fixed twists. -/
theorem mixed_insertion_uniform (S : ℕ → Finset ℕ) (γ : ℕ → ℕ → ℝ)
    {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ᶠ k in atTop, ∑ s ∈ S k, |γ k s| * √(s:ℝ) ≤ G) :
    Tendsto (fun k => mixedCorrection (R k) P a (S k) (γ k) L) atTop (𝓝 0) := by
  let t := (1/3-a)/6
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨M,hM,hm⟩ := sharp_growth ha ht
  obtain ⟨D,hD,hd⟩ := Cost.divisorBound _ ht
  obtain ⟨W,K₀,_,he⟩ := TraceBounds.equation_2_4 (R 0) ht H F
  have hf := Cost.ranges (zero_lt_one.trans_le (period_ge (R 0))) hL
    (le_refl (0:ℝ)) ha (by linarith)
  let C := M^2 * D * Cost.zetaBound t * G * W * √L
  have hl : Tendsto (fun k => C*K (Joint.first (R k))^(-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop ht).comp hw).const_mul C
  apply squeeze_zero_norm' _ hl
  filter_upwards [hg,hw.eventually hf,hw.eventually (eventually_ge_atTop K₀)]
    with k hgk hfk hk
  obtain ⟨hr₁,hr₂,hxk,_,hq⟩ := hfk _ (period_ge (R k)) (by simp [period,h₁ k,h₂ k])
  have hq' : 0 < period (R k) := zero_lt_one.trans_le (period_ge (R k))
  have htr := he (R k) (h₁ k) (h₂ k) hk _ hr₁ (by
    rw [Real.rpow_neg hq'.le,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact hq)
  rw [Real.norm_eq_abs,show -t = -(1/3:ℝ)+5*t+a by unfold t; ring]
  exact mixed_insertion_bound (R k) P (S k) (γ k) ht hD hd hL hM hG
    (sharpSeq_bound _ (hm (Joint.first (R k)) P))
    (sharpSeq_bound _ (hm (Joint.second (R k)) P)) hgk hr₂ hxk htr

theorem mixed_insertion (S : Finset ℕ) (γ : ℕ → ℝ) :
    Tendsto (fun k => mixedCorrection (R k) P a S γ L) atTop (𝓝 0) :=
  mixed_insertion_uniform R P H F ha ha' hw h₁ h₂ hL (fun _ => S) (fun _ => γ)
    (G := ∑ s ∈ S, |γ s| * √(s:ℝ)) (by positivity) (Eventually.of_forall fun _ => le_rfl)

theorem mixed_insertion_normalized (S : Finset ℕ) (γ : ℕ → ℝ) :
    Tendsto (fun k => mixedCorrection (R k) P a S γ L /
      (4 * (box (Joint.first (R k)) P a).normalizer *
        (box (Joint.second (R k)) P a).normalizer)) atTop (𝓝 0) := by
  have ht := (mixed_insertion R P H F ha ha' hw h₁ h₂ hL S γ).norm
  rw [norm_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with k
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  apply div_le_self (abs_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (h_one _ (valid _ _ ha)))
    (h_one _ (valid _ _ ha))

end QuadraticTwists.Arithmetic.Sieve
