import QuadraticTwists.SmallProductTrace
import QuadraticTwists.CrossUniformLocal

/-! # Theorem 20.3. Mixed error for two moving boxes up to exponent 1/3

The full length follows from a weighted trace estimate. Both the smooth
profiles and the Hecke coefficients may vary with the weight. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology TraceError Aggregate Finset Squarefree

theorem subpower {q k : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hk : ∀ n, 1 < k n)
    (hs : Tendsto (fun n => log (q n) / log (k n)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in atTop, q n ≤ k n^δ := by
  filter_upwards [hs.eventually_lt_const hd] with n h
  have hx := zero_lt_one.trans (hk n)
  rw [← Real.log_le_log_iff (hq n) (by positivity),Real.log_rpow hx]
  exact ((div_lt_iff₀ (Real.log_pos (hk n))).mp h).le

theorem period_bound (R : ℕ → Pair)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, TraceError.period (R k) ≤ K (left (R k))^δ := by
  have hi' := subpower (fun k => Nat.cast_pos.mpr (R k).D₁.positive)
    (fun k => weight_gt (left (R k))) hi (half_pos hd)
  have hj' := subpower (fun k => Nat.cast_pos.mpr (R k).D₂.positive)
    (fun k => weight_gt (left (R k))) hj (half_pos hd)
  filter_upwards [hi',hj'] with k h₁ h₂
  have hx := zero_lt_one.trans (weight_gt (left (R k)))
  have hp := Nat.le_of_dvd (Nat.mul_pos (R k).D₁.positive (R k).D₂.positive) (Nat.lcm_dvd_mul _ _)
  calc
    _ ≤ ((R k).D₁.q:ℝ)*(R k).D₂.q := by unfold TraceError.period; exact_mod_cast hp
    _ ≤ K (left (R k))^(δ/2) * K (left (R k))^(δ/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx,add_halves]

theorem moving_profile_bound (R : Pair) (P S : Finset ℕ) (γ : ℕ → ℝ)
    {L a t D G C : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (ht : 0 < t) (hd : 0 < D)
    (hd' : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hg : 0 ≤ G) (hg' : ∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G)
    {w : Divisor (box (Joint.first R) P a).Place → ℝ}
    {v : Divisor (box (Joint.second R) P a).Place → ℝ}
    (hw : onBox (box (Joint.first R) P a) w) (hv : onBox (box (Joint.second R) P a) v)
    (hr : Cost.radius L a (K (left R)) ≤ K (left R)) (hx : K (left R)^a ≤ K (left R))
    (he : Aggregate.weighted (Cost.radius L a (K (left R))) (mixedError R) ≤
      C*K (left R)^(-(1/3:ℝ)+t) * √(Cost.radius L a (K (left R)))) :
    |profileError R P S γ L a w v| ≤
      (exp (4*Cost.zetaBound (t/a))^2 * D * Cost.zetaBound t * G * C * √L) *
        K (left R)^(-(1/3:ℝ)+5*t+a) := by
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
  refine (insertion hb).trans ((mul_le_mul_of_nonneg_left he hY).trans_eq ?_)
  have heq : k ^ (-(1/3:ℝ)+5*t+a) = k ^ (-(1/3:ℝ)+t) * (k ^ t)^4 * k^a := by
    rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk, ← Real.rpow_add hk]
    push_cast
    ring_nf
  unfold Cost.radius Y
  rw [Real.sqrt_mul hL.le,Real.sqrt_sq (Real.rpow_nonneg hk.le _),heq]
  unfold k
  ring

theorem moving_profile_limit (R : ℕ → Pair) (P S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    {G : ℝ} (hg : 0 ≤ G) (hγ : ∀ᶠ k in atTop, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {a L : ℝ} (ha : 0 < a)
    (ha' : a < 1/3) (hl : 1 ≤ L)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k)) :
    Tendsto (fun k => profileError (R k) P S (γ k) L a (w k) (v k)) atTop (𝓝 0) := by
  let t := (1/3-a)/6
  let δ := t/20
  have ht : 0 < t := by unfold t; linarith
  have hd : 0 < δ := by unfold δ; positivity
  have ha3 : a < (1-2*δ)/3 := by unfold δ t; linarith
  obtain ⟨D,hD,hd'⟩ := Cost.divisorBound t ht
  obtain ⟨C,k₀,_,he⟩ := uniform_trace ht ⟨H,hh,A⟩ F
  let W := exp (4*Cost.zetaBound (t/a))^2 * D * Cost.zetaBound t * G * C * √L
  have hlim := ((tendsto_rpow_neg_atTop ht).comp hk).const_mul W
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hγ,period_bound R hi hj hd,hk.eventually (eventually_ge_atTop k₀),
    hk.eventually (Cost.ranges zero_lt_one hl hd.le ha ha3)] with k hγk hq hk₀ hr
  let x := K (left (R k))
  let q := TraceError.period (R k)
  have hx : 1 ≤ x := (weight_gt _).le
  have hx' := zero_lt_one.trans_le hx
  have hq' : 1 ≤ q := period_ge (R k)
  have hp (n : ℕ) : q^n ≤ x^(δ*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast hx'.le]
    exact pow_le_pow_left₀ (zero_le_one.trans hq') hq n
  have h2 : q^2 ≤ x^(1/12:ℝ) := (hp 2).trans (Real.rpow_le_rpow_of_exponent_le hx
    (by push_cast; unfold δ t; linarith))
  have h5 : q^5 ≤ x^(t/4) := (hp 5).trans (Real.rpow_le_rpow_of_exponent_le hx
    (by push_cast; unfold δ; linarith))
  obtain ⟨hV,hV',hxk,_,hfit⟩ := hr q hq' (by rw [one_mul]; exact hq)
  have htr := he (R k) hk₀ h2 h5 _ hV hfit
  rw [Real.norm_eq_abs]
  refine (moving_profile_bound (R k) P S (γ k) hl ha ht hD hd' hg hγk
    (hw k) (hv k) hV' hxk htr).trans_eq ?_
  change W*x^(-(1/3:ℝ)+5*t+a) = W*x^(-t)
  rw [show -(1/3:ℝ)+5*t+a = -t by unfold t; ring]

open HarmonicBox MixedTransport CrossTransport

theorem moving_spectral_remainder (R : ℕ → Pair) (P S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    {G : ℝ} (hg : 0 ≤ G) (hγ : ∀ᶠ k in atTop, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {a L : ℝ} (ha : 0 < a)
    (ha' : a < 1/3) (hl : 1 ≤ L)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k))
    (g : ∀ k, Fin (R k).F.d → ℝ)
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ k i, g k i * test (Joint.first (R k)) P i * test (Joint.second (R k)) P i =
      ∑ s ∈ S, γ k s * eigen (R k).F i s) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => g k i * (X.profileValue (w k) i * Y.profileValue (v k) i)) -
      4*Lproduct (R k)*(∑ s ∈ S, γ k s * crossCoeff (R k).D₁ (R k).D₂ s) *
        paired X Y (w k) (v k) (kernel (R k)) / (4*X.normalizer*Y.normalizer)) atTop (𝓝 0) := by
  have he := (moving_profile_limit R P S γ hg hγ A H hh F ha ha' hl hk hi hj w v hw hv).norm
  rw [norm_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards with k
  have hsplit := CrossTransport.split (R k) P ha hh (w k) (v k) (hw k) (hv k) (g k) S (γ k) hs (ht k)
  dsimp only at hsplit ⊢
  rw [hsplit,add_div,add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  apply div_le_self (abs_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (h_one _ (valid _ _ ha)))
    (h_one _ (valid _ _ ha))

theorem moving_local_remainder (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {a : ℝ} (ha : 0 < a)
    (ha' : a < 1/3)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k)) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => eigen (R k).F i r * (X.profileValue (w k) i * Y.profileValue (v k) i)) -
      4*Lproduct (R k)*(if r = 1 then (∏ p ∈ P, (1-alpha (R k).D₁ p*alpha (R k).D₂ p)) else 0) *
        paired X Y (w k) (v k) (kernel (R k)) / (4*X.normalizer*Y.normalizer)) atTop (𝓝 0) := by
  obtain ⟨S,γ,L,G,hL,hG,hs,hγ,he,hc⟩ := MixedCorrection.moving_expansion R P hp hr hh
  have ht := moving_spectral_remainder R P S γ hG (Eventually.of_forall hγ) A H hh F ha ha'
    hL hk hi hj w v hw hv (fun k i => eigen (R k).F i r) hs he
  simpa only [hc] using ht

/-- The nonconstant local modes for moving small conductors vanish even without zero exclusion. -/
theorem moving_nonconstant (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {a : ℝ} (ha : 0 < a)
    (ha' : a < 1/3)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k))
    (hne : r ≠ 1) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => eigen (R k).F i r * (X.profileValue (w k) i * Y.profileValue (v k) i)))
      atTop (𝓝 0) := by
  simpa only [if_neg hne,mul_zero,zero_mul,zero_div,sub_zero] using
    moving_local_remainder R P hp hr A H hh F ha ha' hk hi hj w v hw hv

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
