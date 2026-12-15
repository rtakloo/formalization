import QuadraticTwists.ResonatorUniform
import QuadraticTwists.ResonatorHolder

/-! # From agreement-prime data to the count of exponential large values -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance

def threshold (R : Pair) (c : ℝ) := exp (c*scale (K (left R)))

structure PrimeRows (R : ℕ → Pair) (B : ℕ → Table) (Y : ℕ → ℝ) (a b θ : ℝ) : Prop where
  fit : ∀ᶠ k in atTop, (B k).fit (R k)
  grow : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop, ∀ p : ↥(B k).S, 2 ≤ (p.val:ℝ)^s
  small : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop, ∀ p,
    (B k).P.u p ≤ s ∧ |(B k).P.g p| ≤ s ∧ (B k).P.ℓ p ≤ s*(a*log (K (left (R k))))
  identity : ∀ᶠ k in atTop, ∀ p, 0 < (B k).P.ℓ p ∧
    ((B k).P.g p)^2 = Y k * (B k).P.u p / (B k).P.ℓ p
  primes : ∀ᶠ k in atTop,
    b * scale (K (left (R k))) ≤ 2 * (∑ p, (B k).P.u p) ∧
    Y k*(∑ p, (B k).P.u p) + 5*(∑ p, (B k).P.u p*(B k).P.ℓ p) ≤
      θ*(a*log (K (left (R k))))
  squares : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop, (B k).cost ≤ s * log (K (left (R k)))

theorem fixed_cubic (hc : Cubic) (hw : Weight) (J : ℕ → Instance)
    (hk : Tendsto (fun k => K (J k)) atTop atTop) (q : ℕ)
    (hq : ∀ k, (J k).D.q = q) (hs : ∀ k, sign (J k).F (J k).D = 1)
    {t : ℝ} (ht : 0 < t) : ∀ᶠ k in atTop,
      (∀ i, 0 ≤ central (J k) i) ∧ mean (J k).F (fun i => central (J k) i ^ 3) ≤ K (J k)^t := by
  obtain ⟨N,hN⟩ := cubic_uniform hc hw (half_pos ht)
  filter_upwards [hk.eventually (eventually_ge_atTop N),hk.eventually (eventually_ge_atTop (q:ℝ)),
    ((tendsto_rpow_atTop (half_pos ht)).comp hk).eventually (eventually_ge_atTop (q:ℝ))]
    with k hn hq' hm
  have hp := zero_lt_one.trans (weight_gt (J k))
  obtain ⟨hx,hy⟩ := hN (J k) hn (by rw [hq]; exact hq') (hs k)
  rw [hq] at hy
  refine ⟨hx,hy.trans ?_⟩
  change (q:ℝ) ≤ K (J k)^(t/2) at hm
  apply (mul_le_mul_of_nonneg_right hm (show 0 ≤ K (J k)^(t/2) by positivity)).trans
  rw [← Real.rpow_add hp,add_halves]

set_option maxHeartbeats 600000 in
theorem count_from_primes (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hcub : Cubic) (hw : Weight)
    (P : Pair) (R : ℕ → Pair) (h₁ : ∀ k, (R k).D₁ = P.D₁) (h₂ : ∀ k, (R k).D₂ = P.D₂)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop) (hL : 0 < Lproduct P)
    {B : ℕ → Table} {Y : ℕ → ℝ} {a b c θ ε : ℝ} (ha : 0 < a) (ha' : a < 1/4)
    (hθ : 0 < θ) (hθ' : θ < 1) (hc : 0 < c) (hb : c < b)
    (h : PrimeRows R B Y a b θ) (he : 0 < ε) :
    ∀ᶠ k in atTop, (K (left (R k)))^(1-ε) ≤
      ((hits (R k) (threshold (R k) c) (threshold (R k) c)).card : ℝ) := by
  let t := (1/2 - 2*a)/8
  have ht : 0 < t := by unfold t; linarith
  have ht' : 2*a+4*t < 1/2 := by unfold t; linarith
  obtain ⟨M,hM⟩ := uniform_moments H A hh F ha ha' ht ht' hL
  obtain ⟨U,G,η,hU,hG,hη,hT⟩ := tilt_choice hθ hθ'
  obtain ⟨D,hd,hgain⟩ := gain_choice hk hc hb (Lproduct P)
  obtain ⟨s,hs,hlocal⟩ := local_small hd
  have hε : 0 < ε/24 := by positivity
  obtain ⟨N,hN⟩ := weight_uniform hw hε
  have hinv : Tendsto (fun k => 1 / (K (left (R k)))^(ε/24)) atTop (𝓝 0) := by
    simpa only [one_div] using ((tendsto_rpow_atTop hε).comp hk).inv_tendsto_atTop
  have hq := ((tendsto_rpow_atTop ht).comp hk).eventually
    (eventually_ge_atTop ((P.D₁.q:ℝ)*P.D₂.q))
  have hx := fixed_cubic hcub hw (fun k => left (R k)) hk P.D₁.q
    (fun k => congrArg Twist.q (h₁ k)) (fun k => (R k).admissible₁) hε
  have hy := fixed_cubic hcub hw (fun k => Joint.second (R k)) hk P.D₂.q
    (fun k => congrArg Twist.q (h₂ k)) (fun k => (R k).admissible₂) hε
  filter_upwards [hk.eventually (eventually_ge_atTop M),hk.eventually (eventually_ge_atTop N),
    hq,hx,hy,h.fit,h.grow t ht,h.squares t ht,h.small s hs,h.small η hη,h.identity,h.primes,
    power_choice hk h.squares he,hgain,hinv.eventually_lt_const hL]
    with k hm hn hq' hX hY hf hg hcost hsm hsm' hi hp he' hgain' hl
  have hK := weight_gt (left (R k))
  have hL' : Lproduct (R k) = Lproduct P := congrArg (limUnder atTop)
    (show partialL (R k) = partialL P by funext n; rw [partialL,partialL,h₁,h₂])
  have hi' (p) := hlocal _ _ ((B k).P.u0 p) (hsm p).1 (hsm p).2.1
  have hbud := (B k).P.cost_bound (Y := Y k) (B := 1)
    (fun p => (hi' p).1) (fun p => (hi p).2) (fun p => (hi p).1)
  rw [show (2:ℝ)+3*1=5 by norm_num] at hbud
  have hpos := mul_pos ha (Real.log_pos hK)
  obtain ⟨hsm₀,hgap⟩ := hT _ _ hpos (hbud.trans hp.2)
  have hkeep := (B k).P.keep_mixed (div_pos hG hpos) hU (fun p => hsm₀ _ (hsm' p).2.2) hgap
  have hfactor := (B k).P.exp_gain hL (fun p => (hi' p).2.2) (hgain' _ hp.1)
  have hm' := hM (R k) hm (by rw [h₁,h₂]; exact hq') hL'.ge
    (B k) hf (fun p => (hi' p).2.1) hg hcost
  have hxy := hm'.xy
  rw [hL'] at hxy
  have hs' := (B k).P.surplus hL hm'.fx hm'.fy hxy hkeep hfactor
  exact exponential_count (F := (R k).F) (fun i => (hN _ hn i).1) (zero_lt_one.trans hK)
    (exp_pos _).le hX.1 hY.1 ((B k).r (R k) a) (fun i => (hN _ hn i).2)
    hX.2 hY.2 (hm'.power.trans he') (hl.le.trans hs')

end QuadraticTwists.Arithmetic.Large
