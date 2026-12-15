import QuadraticTwists.CrossAsymptotic

/-! Discharge the width condition in the weighted limit for polynomial conductor growth. -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler.MovingPair
open Filter Topology
open scoped ContDiff

theorem width_bound {θ B : ℝ} (hθ : 0 < θ) (hB : 0 < B)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ k in atTop, ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ K k ^ B →
      (Ratio.splitJ n : ℝ)^2 ≤ θ * Real.log (K k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)).eventually
      (ge_mem_nhds (show 0 < θ * Real.log 2 / (2*B) by positivity)))
  have hu := (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  filter_upwards [hK.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_ge_atTop (((M:ℝ)+1)^2))] with k hk hk'
  intro n hn hnk
  let m := Nat.log 2 n
  let J := Ratio.splitJ n
  change (J:ℝ)^2 ≤ _
  by_cases h : J ≤ M+1
  · exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h : (J:ℝ) ≤ M+1) 2).trans hk'
  have hm : m ≠ 0 := by
    intro e
    have : J = 1 := by change Nat.log 2 m + 1 = 1; simp [e]
    omega
  have hpow : (2:ℝ)^J ≤ 2*m := by
    change (2:ℝ)^(Nat.log 2 m + 1) ≤ _
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hm) (by norm_num)
  have hlog : (m:ℝ) * Real.log 2 ≤ B * Real.log (K k) := by
    rw [← Real.log_rpow hk, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact (show (2:ℝ)^m ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hn).trans hnk
  have hj := hM J (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hj
  apply le_of_mul_le_mul_right _ (show 0 < 2*B by positivity)
  linarith only [hj, mul_le_mul_of_nonneg_left hpow (mul_pos hθ hl).le,
    mul_le_mul_of_nonneg_left hlog hθ.le]

def size (a : MovingPair) := a.i*a.j*∏ p ∈ a.P, p

theorem weighted_polynomial (a : ℕ → MovingPair) {C θ B : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) (hB : 0 < B) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hg : ∀ᶠ k in atTop, (a k).good θ (K k) (t k))
    (hn : ∀ᶠ k in atTop, ((a k).size : ℝ) ≤ K k ^ B)
    {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    Tendsto (fun k => (a k).weighted (θ * Real.log (K k)) h) atTop
      (𝓝 (((∫ y in Set.Ioi (0:ℝ), h y : ℝ) : ℂ)^2)) := by
  refine weighted_limit a hH hθ hK ht htK hg ?_ hd hs
  filter_upwards [hn,width_bound hθ hB hK] with k hk hbound
  exact hbound _ (mul_ne_zero (a k).nz.out
    (Finset.prod_ne_zero_iff.mpr fun p hp => ((a k).primes p hp).ne_zero)) hk


/-- The threshold is independent of the pair, including when the admissible set
is empty for infinitely many indices. -/
theorem weighted_uniform {C θ B : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) (hB : 0 < B) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a : MovingPair, a.good θ (K k) (t k) → (a.size : ℝ) ≤ K k ^ B →
      ‖a.weighted (θ * Real.log (K k)) h - (((∫ y in Set.Ioi (0:ℝ), h y : ℝ) : ℂ)^2)‖ < ε := by
  by_contra hn
  rw [eventually_atTop] at hn
  push_neg at hn
  choose f hf a hg hb hbad using hn
  have htop : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hl := weighted_polynomial a hH hθ hB (hK.comp htop) (ht.comp htop)
    (htop.eventually htK) (Eventually.of_forall hg) (Eventually.of_forall hb) hd hs
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hl ε he).exists
  rw [dist_eq_norm] at hk
  exact not_lt_of_ge (hbad k) hk

end QuadraticTwists.Exceptions.PairEuler.MovingPair
