import QuadraticTwists.ProductEstimate
import QuadraticTwists.ProfileRegroup
import QuadraticTwists.MixedCost

/-! The product-conductor error summed over the grouped Hecke coefficients in §20.3. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Filter Topology TraceError Aggregate Finset Squarefree

theorem product_weighted (R : Pair) {V C : ℝ} (hv : 0 ≤ V) (hc : 0 ≤ C)
    (he : ∀ r ∈ indices V, |mixedError R r| ≤ C * √((R.D₁.q:ℝ)*R.D₂.q*r)) :
    Aggregate.weighted V (mixedError R) ≤ V * (C * √((R.D₁.q:ℝ)*R.D₂.q)) := by
  unfold Aggregate.weighted
  calc
    _ ≤ ∑ _r ∈ indices V, C * √((R.D₁.q:ℝ)*R.D₂.q) := by
      refine sum_le_sum fun r hr => ?_
      have hr' : 0 < r := (mem_Icc.mp hr).1
      rw [div_le_iff₀ (by positivity)]
      exact (he r hr).trans_eq (by rw [Real.sqrt_mul (by positivity),mul_assoc])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_indices hv) (by positivity)

def profileError (R : Pair) (P S : Finset ℕ) (γ : ℕ → ℝ) (L a : ℝ)
    (w : Divisor (box (Joint.first R) P a).Place → ℝ)
    (v : Divisor (box (Joint.second R) P a).Place → ℝ) :=
  ∑ r ∈ indices (Cost.radius L a (K (left R))),
    Cost.grouped S γ (profileSeq (box (Joint.first R) P a) w)
      (profileSeq (box (Joint.second R) P a) v) (K (left R)^a) r * mixedError R r

theorem profile_error_bound (R : Pair) (P S : Finset ℕ) (γ : ℕ → ℝ)
    {L a t D G C : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (ht : 0 < t) (hd : 0 < D)
    (hd' : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hg : 0 ≤ G) (hg' : ∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G)
    {w : Divisor (box (Joint.first R) P a).Place → ℝ}
    {v : Divisor (box (Joint.second R) P a).Place → ℝ}
    (hw : onBox (box (Joint.first R) P a) w) (hv : onBox (box (Joint.second R) P a) v)
    (hr : Cost.radius L a (K (left R)) ≤ K (left R)) (hx : K (left R)^a ≤ K (left R))
    (hc : 0 ≤ C) (he : ∀ r ∈ indices (Cost.radius L a (K (left R))),
      |mixedError R r| ≤ C * K (left R)^(-1/2+t) * √((R.D₁.q:ℝ)*R.D₂.q*r)) :
    |profileError R P S γ L a w v| ≤
      (exp (4*Cost.zetaBound (t/a))^2 * D * Cost.zetaBound t * G * L * C) *
        K (left R)^(-1/2+5*t+2*a) * √((R.D₁.q:ℝ)*R.D₂.q) := by
  let k := K (left R)
  have hk : 0 < k := zero_lt_one.trans (weight_gt _)
  have hL := zero_lt_one.trans_le hl
  have hz := Cost.zeta_nonneg t
  let Y := (exp (4*Cost.zetaBound (t/a))*k^t)^2 * (D*k^t) * (k^t*Cost.zetaBound t) * G
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hV : 0 ≤ Cost.radius L a k := by unfold Cost.radius; positivity
  have hb : ∀ r ∈ indices (Cost.radius L a k),
      |Cost.grouped S γ (profileSeq (box (Joint.first R) P a) w)
        (profileSeq (box (Joint.second R) P a) v) (k^a) r| ≤ Y / √(r:ℝ) := by
    intro r hi
    have hp : 0 < r := (mem_Icc.mp hi).1
    have hk' : (r:ℝ) ≤ k := (le_index hi hV).trans hr
    exact Cost.grouped_bound ht hd hd' hp hk' (by positivity) hx
      (show 0 ≤ exp (4*Cost.zetaBound (t/a))*k^t by positivity)
      (profileSeq_growth _ _ ha ht hw) (profileSeq_growth _ _ ha ht hv) hg'
  have hh := product_weighted R hV (show 0 ≤ C*k^(-1/2+t) by positivity) he
  refine (insertion hb).trans ((mul_le_mul_of_nonneg_left hh hY).trans_eq ?_)
  have e : k^(-1/2+5*t+2*a) = k^(-1/2+t) * (k^t)^4 * (k^a)^2 := by
    rw [← Real.rpow_mul_natCast hk.le,← Real.rpow_mul_natCast hk.le,
      ← Real.rpow_add hk,← Real.rpow_add hk]
    push_cast
    ring_nf
  unfold Y Cost.radius
  rw [show K (left R)^(-1/2+5*t+2*a) = _ from e]
  ring

theorem profile_error_limit (R : ℕ → Pair) (P S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    {G : ℝ} (hg : 0 ≤ G) (hγ : ∀ᶠ k in atTop, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {δ M a L : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (ha' : a < (1-2*δ)/4) (hl : 1 ≤ L)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k)) :
    Tendsto (fun k => profileError (R k) P S (γ k) L a (w k) (v k)) atTop (𝓝 0) := by
  let t := (1/2-δ-2*a)/6
  have ht : 0 < t := by unfold t; linarith
  have ha3 : a < (1-2*δ)/3 := by linarith
  obtain ⟨D,hD,hd'⟩ := Cost.divisorBound t ht
  obtain ⟨C,k₀,hC,he⟩ := ProductTail.mixed_trace A H hh F (Cost.margin_pos ha ha3) ht
  let W := exp (4*Cost.zetaBound (t/a))^2 * D * Cost.zetaBound t * G * L * C
  have hW : 0 ≤ W := by
    have hz := Cost.zeta_nonneg t
    have hL := zero_lt_one.trans_le hl
    unfold W
    positivity
  have hlim := ((tendsto_rpow_neg_atTop ht).comp hk).const_mul (W*M)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hγ,hi,hj,hk.eventually (eventually_ge_atTop k₀),
    hk.eventually (Cost.ranges hm hl hd ha ha3)] with k hγk h₁ h₂ hk₀ hr
  let x := K (left (R k))
  let q := max ((R k).D₁.q:ℝ) ((R k).D₂.q:ℝ)
  have hx : 0 < x := zero_lt_one.trans (weight_gt _)
  have hq : 1 ≤ q := le_trans (by exact_mod_cast (R k).D₁.positive) (le_max_left _ _)
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hq' : q ≤ M*x^δ := max_le h₁ h₂
  have hqq : ((R k).D₁.q:ℝ)*(R k).D₂.q ≤ q^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) hq0
  obtain ⟨hV,hV',hx',hfit,_⟩ := hr q hq hq'
  have htr : ∀ r ∈ indices (Cost.radius L a x), |mixedError (R k) r| ≤
      C*x^(-1/2+t)*√(((R k).D₁.q:ℝ)*(R k).D₂.q*r) := by
    intro r hr'
    apply he (R k) hk₀ r (mem_Icc.mp hr').1
    exact (mul_le_mul hqq (le_index hr' (zero_le_one.trans hV)) (by positivity)
      (sq_nonneg _)).trans hfit
  rw [Real.norm_eq_abs]
  apply (profile_error_bound (R k) P S (γ k) hl ha ht hD hd' hg hγk
    (hw k) (hv k) hV' hx' hC.le htr).trans
  have hsq := (Real.sqrt_le_iff.mpr ⟨hq0,hqq⟩).trans hq'
  apply (mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ W*x^(-1/2+5*t+2*a) by positivity)).trans
  change W*x^(-1/2+5*t+2*a)*(M*x^δ) ≤ W*M*x^(-t)
  rw [show -t = -1/2+5*t+2*a+δ by unfold t; ring,Real.rpow_add hx (-1/2+5*t+2*a) δ]
  exact le_of_eq (by ring)

end QuadraticTwists.Arithmetic.Sieve
