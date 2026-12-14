import QuadraticTwists.Residuals

/-! # Lower growth of the sharp squarefree normalizer

Keep the conductor and any fixed set of excluded primes in the local
factor. Only a power of log K is lost when the conductor is polynomial. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Filter Topology Finset

theorem absorb_moving_log {T C t : ℝ} (hT : 0 < T) (hC : 0 < C) (ht : 0 < t)
    {u x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hu : ∀ᶠ k in atTop, 1 ≤ u k ∧ u k ≤ T*x k) :
    ∀ᶠ k in atTop, C*(1+log (u k)) ≤ x k ^ t := by
  have hc := ((tendsto_rpow_atTop ht).comp hx).inv_tendsto_atTop.const_mul (1+log T)
  have hl := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero.comp hx
  have h := (hc.add hl).const_mul C
  rw [mul_zero,zero_add,mul_zero] at h
  filter_upwards [hu,hx.eventually (eventually_gt_atTop 0),h.eventually (ge_mem_nhds zero_lt_one)]
    with k huk hk hb
  change C * ((1+log T) * (x k ^ t)⁻¹ + log (x k) / x k ^ t) ≤ 1 at hb
  rw [← div_eq_mul_inv,← add_div,← mul_div_assoc,div_le_one (Real.rpow_pos_of_pos hk t),
    add_assoc,← log_mul hT.ne' hk.ne'] at hb
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (log_le_log (zero_lt_one.trans_le huk.1) huk.2) 1) hC.le) hb

theorem power_lower {x B L c H t : ℝ} (hx : 0 < x)
    (hl : 0 < L) (hh : 0 < H) (hc : 1/L ≤ c)
    (hs : c*x/H ≤ B) (ht : B*L ≤ x^t) :
    x^(1-t) ≤ H := by
  have h : x ≤ B * L * H := by
    have hj := (div_le_iff₀ hl).mp hc
    have hi := (div_le_iff₀ hh).mp hs
    calc
      _ ≤ c*L*x := by simpa using mul_le_mul_of_nonneg_right hj hx.le
      _ = c*x*L := by ring
      _ ≤ B*H*L := mul_le_mul_of_nonneg_right hi hl.le
      _ = _ := by ring
  rw [Real.rpow_sub hx,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hx t),mul_comm H]
  exact h.trans (mul_le_mul_of_nonneg_right ht hh.le)

theorem lower_normalizer_excluding (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {a δ M t : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M) (ht : 0 < t)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∀ᶠ k in atTop, log (K (J k)) ^ (1-t) ≤ (box (J k) P a).normalizer := by
  have hr := (normalizers J P E hp hd hm ha hw hq).1
  obtain ⟨A,hA,hP⟩ := E
  have hB : 0 < 1/a+1 := by positivity
  have hC : 0 < HarmonicBox.budget A := zero_lt_one.trans_le (HarmonicBox.budget_ge hA)
  obtain ⟨T,hT,hb⟩ := budget_growth J P hd hm hw hq
  have hl := absorb_moving_log (u := fun k => budget (J k) P)
    (C := (1/a+1)*(HarmonicBox.budget A * exp 4)) hT (by positivity) ht
    (Real.tendsto_log_atTop.comp hw) (hb.mono fun k hk => ⟨budget_one _ _,hk⟩)
  filter_upwards [hl,hr.eventually (ge_mem_nhds (lt_add_one (1/a)))] with k hlk hrk
  let B := box (J k) P a
  have hu := budget_one (J k) P
  have hm' := HarmonicBox.mertens_of_standard B hp hA hP hu
  have hc := (HarmonicBox.estimate B hp hm' (budget_bound _ _)).2
  have hL : 0 < Harmonic.ℒ (budget (J k) P) := by
    unfold Harmonic.ℒ
    exact add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hu)
  exact power_lower (log_pos (weight_gt _)) (by positivity)
    (B.normalizer_pos (valid _ _ ha)) hc hrk ((mul_assoc _ _ _).symm.le.trans hlk)

theorem lower_normalizer (J : ℕ → Instance) (E : PrimeEstimates) {a δ M t : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M) (ht : 0 < t)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∀ᶠ k in atTop, log (K (J k)) ^ (1-t) ≤ (box (J k) ∅ a).normalizer :=
  lower_normalizer_excluding J ∅ E (by simp) ha hd hm ht hw hq

end QuadraticTwists.Arithmetic.Sieve
