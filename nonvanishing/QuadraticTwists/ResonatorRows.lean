import QuadraticTwists.ResonatorTune

/-! # Producing the prime rows with the full exponent range -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance

theorem prime_rows (P : Pair) (R : ℕ → Pair)
    (h₁ : ∀ k, (R k).D₁ = P.D₁) (h₂ : ∀ k, (R k).D₂ = P.D₂)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    {a b β M θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hθ : b^2/(2*β) < θ*a)
    (hm : ∀ᶠ t : ℝ in atTop, β ≤ 2*t*size P t M) :
    PrimeRows R (fun k => tuned P M b (K (left (R k))))
      (fun k => tune P M b (K (left (R k)))) a b θ := by
  let W := fun k => K (left (R k))
  have hl : Tendsto (fun k => log (W k)) atTop atTop := Real.tendsto_log_atTop.comp hk
  have ht : Tendsto (fun k => width (W k)) atTop atTop := Real.tendsto_log_atTop.comp hl
  have hz : Tendsto (fun k => scale (W k)) atTop atTop := scale_tendsto hk
  have h1 := hl.eventually (eventually_gt_atTop 1)
  have h2 := ht.eventually hm
  constructor
  · filter_upwards with k
    unfold Table.fit
    rw [h₁,h₂]
    exact table_fit _ _ _ _ _
  · intro s hs
    filter_upwards [((tendsto_rpow_atTop hs).comp hl).eventually
      (eventually_ge_atTop 2),h1] with k hu hw
    intro p
    have hp := (in_window P p.property).2.2.1
    change exp (log (log (W k))) < (p.val:ℝ) at hp
    rw [Real.exp_log (zero_lt_one.trans hw)] at hp
    exact hu.trans (Real.rpow_le_rpow (zero_le_one.trans hw.le) hp.le hs.le)
  · intro s hs
    filter_upwards [h1,h2,ht.eventually (eventually_ge_atTop ((b/β/s)^2)),
      hz.eventually (eventually_ge_atTop 1),hz.eventually (eventually_ge_atTop (M/(s*a)))]
      with k hw hu ht' hz' hz''
    apply tuned_small P M b (W k) hw hb hβ hu hs
    · rw [mul_comm s,← div_le_iff₀ hs]
      exact Real.le_sqrt_of_sq_le ht'
    · rw [mul_comm (s*a),← div_le_iff₀ (by positivity)]
      exact hz''.trans (by nlinarith)
  · filter_upwards with k
    exact table_identity _ _ _ _ _
  · let C := b^2/(2*β)
    have hd : 0 < θ*a-C := sub_pos.mpr hθ
    filter_upwards [h1,h2,hz.eventually (eventually_ge_atTop (5*M*b/2/(θ*a-C)))]
      with k hw hu hz'
    let t := width (W k)
    let z := scale (W k)
    let B := tuned P M b (W k)
    have ht' : 0 < t := Real.log_pos hw
    have hz0 : 0 < z := Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hw) ht')
    obtain ⟨hg,_,hy⟩ := calibrated P M b (W k) hw hb hβ hu
    refine ⟨hg.ge,?_⟩
    have hU : (∑ p, B.P.u p) = b*z/2 := by
      change 2 * (∑ p, B.P.u p) = b*z at hg
      linarith only [hg]
    have hv : (∑ p, B.P.u p * B.P.ℓ p) ≤ M*t * (∑ p, B.P.u p) :=
      table_weight _ _ _ _ _
    rw [hU] at hv
    have hh : 5*(∑ p, B.P.u p * B.P.ℓ p) ≤ (θ*a-C)*log (W k) := by
      apply (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 5 by norm_num)).trans
      rw [← scale_sq hw]
      change 5 * (M*t * (b*z/2)) ≤ (θ*a-C)*(z^2*t)
      have hq : 5*M*b/2 ≤ z*(θ*a-C) := (div_le_iff₀ hd).mp hz'
      linarith only [mul_le_mul_of_nonneg_right hq (mul_pos hz0 ht').le]
    exact (add_le_add hy hh).trans_eq (show C*log (W k)+(θ*a-C)*log (W k) =
      θ*(a*log (W k)) by ring)
  · intro s hs
    filter_upwards [h1,h2,ht.eventually (eventually_ge_atTop (b^2/(2*β)/s))] with k hw hu ht'
    have ht0 := Real.log_pos hw
    have hcost := table_cost P (width (W k)) M (tune P M b (W k)) (abs_nonneg _)
    have hy := (calibrated P M b (W k) hw hb hβ hu).2.2
    apply le_of_mul_le_mul_right _ ht0
    apply (hcost.trans hy).trans
    have hsq := (div_le_iff₀ hs).mp ht'
    linarith only [mul_le_mul_of_nonneg_right hsq (zero_le_one.trans hw.le)]

end QuadraticTwists.Arithmetic.Large
