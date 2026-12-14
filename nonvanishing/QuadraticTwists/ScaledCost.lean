import QuadraticTwists.Scaled

/-! # Absorption of the simultaneous lattice and Mellin costs -/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox Arithmetic Arithmetic.TraceError Real

theorem log_costs {K t : ℝ} (hk : 2 ≤ K) (hl : 1 < log K) (ht : 0 < t) :
    (1+log (log K))^2 ≤ (2/t*K^t)^2 ∧
    boxCount K ≤ ((1+1/log 2)/t*K^t)^2 ∧
    √(log (2*K)) ≤ 2/t*K^t := by
  have hp : 0 < K := by linarith
  have hj : 0 < log K := zero_lt_one.trans hl
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hb := Real.log_le_rpow_div hp.le ht
  have h : 2*log K ≤ 2/t*K^t :=
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine ⟨pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hl.le))
    (le_trans ?_ h) 2, (dyadic_count hk).trans ?_, le_trans ?_ h⟩
  · linarith [Real.log_le_self hj.le]
  · apply pow_le_pow_left₀ (by positivity) _ 2
    calc
      _ ≤ log K + log K / log 2 := by gcongr
      _ = (1+1/log 2) * log K := by ring
      _ ≤ (1+1/log 2) * (K^t/t) := by gcongr
      _ = _ := by ring
  · rw [Real.log_mul (by norm_num) hp.ne',Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hlog : log 2 ≤ log K := Real.log_le_log (by norm_num) hk
    nlinarith

theorem divisor_cost {d K t : ℝ} (hd : 0 < d) (hk : 2 ≤ K) (ht : 0 < t)
    (h : ∀ n : ℕ, 0 < n → tau n ≤ d * (n:ℝ)^t) :
    ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ d * 2^t * K^t := by
  intro n hn
  have hp : 0 < K := by linarith
  by_cases hn' : 0 < n
  · refine (h n hn').trans ?_
    rw [mul_assoc,← Real.mul_rpow (by norm_num) hp.le]
    gcongr
  · obtain rfl := Nat.eq_zero_of_not_pos hn'
    simpa [tau] using (show 0 ≤ d * 2^t * K^t by positivity)

theorem denom_cost {K : ℝ} (hk : 2 ≤ K) :
    8*π / √(2*π*(K-1)) ≤ 8*π * K^(-(1/2:ℝ)) := by
  have hp : 0 < K := by linarith
  rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith [Real.two_le_pi]

/-- The three divisor factors and five logarithmic factors each use
one sixteenth of ε. The remaining half is available for separation. -/
theorem absorb {C A ε : ℝ} (hc : 1 ≤ C) (ha : 0 ≤ A) (he : 0 < ε) (h : Cost.DivisorBound) :
    ∃ D K₀ : ℝ, 0 ≤ D ∧ 2 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → 1 < Real.log K ∧
      ∃ T : ℝ, 0 < T ∧ (∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ T) ∧
      ∀ l R B : ℝ, 0 < l → 0 < R → 0 ≤ B → B ≤ A*K^(ε/2) →
        SaddleMellin.constant * (1+log (log K))^2 * bill K C T l R B ≤
        D * K ^ (-(1/3:ℝ)+ε) * l^(2/3:ℝ) * √R := by
  let t := ε/16
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨d,hd,hτ⟩ := h t ht
  let d' := d * 2^t
  have hd' : 0 < d' := by unfold d'; positivity
  have hm := SaddleMellin.constant_pos
  have hc' := zero_lt_one.trans_le hc
  let D := SaddleMellin.constant * (2/t)^2 *
    (d' * 2 * ((8*π) * A * (((1+1/log 2)/t)^2 *
      (d'^2 * (240*C) * (2/t)) * Aggregate.Z^2)))
  refine ⟨D, max 2 (exp 2), by unfold D; positivity, le_max_left _ _, ?_⟩
  intro K hK
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hK
  have hp : 0 < K := by linarith
  have hlog : 1 < log K := by
    have hj := Real.log_le_log (exp_pos _) hk'
    rw [Real.log_exp] at hj
    linarith
  refine ⟨hlog, d' * K^t, by positivity, divisor_cost hd hk ht hτ, ?_⟩
  intro l R B hl hr hb hb'
  obtain ⟨h₁,h₂,h₃⟩ := log_costs hk hlog ht
  have h₄ := denom_cost hk
  have hbox : 0 ≤ boxCount K := by unfold boxCount; positivity
  have hpower : (K^t)^8 * K^(-(1/2:ℝ)) * K^(ε/2) * K^(1/6:ℝ) = K^(-(1/3:ℝ)+ε) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    unfold t
    push_cast
    ring
  unfold bill price
  simp only [Nat.cast_one,Real.sqrt_one,one_mul,div_one]
  calc
    _ ≤ SaddleMellin.constant * (2/t*K^t)^2 *
        (d' * K^t * 2 * ((8*π * K^(-(1/2:ℝ))) * (A*K^(ε/2)) *
          (((1+1/log 2)/t*K^t)^2 *
              ((d'*K^t)^2 * (240*C*K^(1/6:ℝ)) * (2/t*K^t) * (l^(2/3:ℝ)*√R)) *
            Aggregate.Z^2))) := by gcongr
    _ = D * ((K^t)^8 * K^(-(1/2:ℝ)) * K^(ε/2) * K^(1/6:ℝ)) * l^(2/3:ℝ) * √R := by
      unfold D
      ring
    _ = _ := by rw [hpower]

end QuadraticTwists.Scaled
