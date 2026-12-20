import QuadraticTwists.DiffTraceZeta
import QuadraticTwists.DiffTraceTaylor

/-! # An iterated Cauchy estimate for the jets of §21

Mathlib carries the Cauchy estimate for the first derivative only.  The
residue polynomials of §21.1 need all of them: the jets of a function
holomorphic on a disc and bounded on its boundary circle are bounded by
the boundary bound over the radius to the power of the order.  The
estimate comes from the Cauchy power series, whose coefficients carry
exactly that bound and whose scaled terms are the iterated derivatives.
For a function merely holomorphic on the unit disc, compactness of a
smaller closed disc then gives jets of at most geometric growth, which is
what the residue polynomials need. -/
noncomputable section
namespace QuadraticTwists.DiffTrace.JetBound
open Metric Complex Real Arithmetic

/-- **The iterated Cauchy estimate.** -/
theorem jet_le {f : ℂ → ℂ} {M r : ℝ} (hr0 : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall 0 r))
    (hb : ∀ θ : ℝ, ‖f (circleMap 0 r θ)‖ ≤ M) (i : ℕ) :
    |jet f i| ≤ M * (r⁻¹)^i := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hb 0)
  have hpi : (0:ℝ) < 2*π := by positivity
  set R : NNReal := ⟨r, hr0.le⟩ with hRdef
  have hRr : ((R : ℝ)) = r := rfl
  have hmem : ∀ θ : ℝ, circleMap 0 (R:ℝ) θ ∈ closedBall (0:ℂ) (R:ℝ) := by
    intro θ
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, hRr, abs_of_pos hr0]
  have hp := hd.hasFPowerSeriesOnBall (R := R) (show (0:NNReal) < R by exact_mod_cast hr0)
  have h1 : ‖(cauchyPowerSeries f 0 (R:ℝ) i) fun _ => (1:ℂ)‖
      ≤ ‖cauchyPowerSeries f 0 (R:ℝ) i‖ := by
    simpa using (cauchyPowerSeries f 0 (R:ℝ) i).le_opNorm (fun _ => (1:ℂ))
  have h2 : ‖cauchyPowerSeries f 0 (R:ℝ) i‖ ≤ M * (r⁻¹)^i := by
    refine le_trans (norm_cauchyPowerSeries_le f 0 (R:ℝ) i) ?_
    have hcont : Continuous (fun θ : ℝ => ‖f (circleMap 0 (R:ℝ) θ)‖) :=
      (hd.continuousOn.comp_continuous (continuous_circleMap 0 (R:ℝ)) hmem).norm
    have hle : (∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 (R:ℝ) θ)‖) ≤ 2*π*M := by
      have h := intervalIntegral.integral_mono_on hpi.le
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2*π))
        (intervalIntegrable_const (c := M)) (fun θ _ => hb θ)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
      exact h
    have hint : ((2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 (R:ℝ) θ)‖) ≤ M := by
      calc ((2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, ‖f (circleMap 0 (R:ℝ) θ)‖)
          ≤ (2*π)⁻¹ * (2*π*M) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M := by field_simp
    have habs : |(R:ℝ)|⁻¹ ^ i = (r⁻¹)^i := by rw [hRr, abs_of_pos hr0]
    rw [habs]
    exact mul_le_mul_of_nonneg_right hint (by positivity)
  refine le_trans ?_ (le_trans h1 h2)
  have hfac := hp.factorial_smul (1:ℂ) i
  have hfpos : (0:ℝ) < (i.factorial:ℝ) := by exact_mod_cast i.factorial_pos
  have h3 : iteratedDeriv i f 0
      = (i.factorial : ℂ) * ((cauchyPowerSeries f 0 (R:ℝ) i) fun _ => (1:ℂ)) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac, nsmul_eq_mul]
  rw [jet, abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos]
  calc |(iteratedDeriv i f 0).re| ≤ ‖iteratedDeriv i f 0‖ := abs_re_le_norm _
    _ = (i.factorial:ℝ) * ‖(cauchyPowerSeries f 0 (R:ℝ) i) fun _ => (1:ℂ)‖ := by
        rw [h3, norm_mul]
        simp
    _ = ‖(cauchyPowerSeries f 0 (R:ℝ) i) fun _ => (1:ℂ)‖ * (i.factorial:ℝ) := by ring

/-- The estimate for a function bounded on the whole unit disc. -/
theorem jet_le_ball {f : ℂ → ℂ} {M r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M) (i : ℕ) :
    |jet f i| ≤ M * (r⁻¹)^i := by
  have hsub : closedBall (0:ℂ) r ⊆ ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hz hr1)
  refine jet_le hr0 (hd.mono hsub) (fun θ => hb _ ?_) i
  refine hsub ?_
  rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr0]

/-- **Jets of a holomorphic function on the disc grow at most
geometrically.**  No bound on the function is assumed: the bound on a
smaller closed disc comes from compactness. -/
theorem jet_geometric {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, |jet f i| ≤ M * 2^i := by
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  have hcirc : ∀ θ : ℝ, circleMap 0 (1/2) θ ∈ closedBall (0:ℂ) (1/2) := by
    intro θ
    rw [mem_closedBall_zero_iff, norm_circleMap_zero]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (mem_closedBall_self (by norm_num)))
  refine ⟨M, hM0, fun i => ?_⟩
  have h := jet_le (M := M) (r := 1/2) (by norm_num) (hd.mono hsub)
    (fun θ => hM _ (hcirc θ)) i
  simpa using h

/-- **The residue polynomial of geometrically bounded jets.**  Each
residue polynomial is a convolution against the exponential coefficients,
so geometric jets give a bound with the exponential of the argument. -/
theorem residue_le {f : JetSeq} {M : ℝ} (hb : ∀ i, |f i| ≤ M * 2^i) (j : ℕ) (u : ℝ) :
    |residue j f u| ≤ (j.factorial : ℝ) * (M * 2^j) * Real.exp |u| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (by simpa using hb 0)
  have hreindex : ∑ k ∈ Finset.range (j+1), |u|^(j-k) / ((j-k).factorial : ℝ)
      = ∑ k ∈ Finset.range (j+1), |u|^k / (k.factorial : ℝ) := by
    rw [← Finset.sum_range_reflect (fun k => |u|^(j-k) / ((j-k).factorial : ℝ)) (j+1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show j + 1 - 1 - k = j - k by omega, show j - (j - k) = k by omega]
  rw [residue, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (j.factorial:ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |convolution f (ec (-u)) j|
      ≤ ∑ k ∈ Finset.range (j+1), |f k * ec (-u) (j-k)| := by
        rw [convolution]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (j+1), (M * 2^j) * (|u|^(j-k) / ((j-k).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have h2 : |ec (-u) (j-k)| = |u|^(j-k) / ((j-k).factorial : ℝ) := by
          rw [ec, abs_div, abs_pow, abs_neg,
            abs_of_nonneg (by positivity : (0:ℝ) ≤ (((j-k).factorial : ℕ):ℝ))]
        rw [abs_mul, h2]
        refine mul_le_mul (le_trans (hb k) ?_) le_rfl (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk') hM
    _ = (M * 2^j) * ∑ k ∈ Finset.range (j+1), |u|^(j-k) / ((j-k).factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (M * 2^j) * Real.exp |u| := by
        rw [hreindex]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg (abs_nonneg u) (j+1)) (by positivity)

open Arithmetic.Sieve in
/-- **The residue polynomial of §21 is of exponential type in the
logarithm.**  Its jets are those of the archimedean factor, holomorphic
on the unit disc, so they grow geometrically and the polynomial is
bounded by a constant times `x^(1/T)` in each direction. -/
theorem B_bound (I : Instance) {T : ℝ} (ht : 1 ≤ T) (hK : 2 < K I) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x →
      |B I T j x| ≤ M * Real.exp (|Real.log x| / T) := by
  obtain ⟨M₀,hM₀,hb⟩ := jet_geometric (arch_diff (q := (I.D.q:ℝ)) hK ht)
  refine ⟨(j.factorial : ℝ) * (M₀ * 2^j), by positivity, fun x hx => ?_⟩
  have ht' : T ≠ 0 := by linarith
  have hxe : Real.exp (T * (Real.log x / T)) = x := by
    rw [mul_div_cancel₀ _ ht', Real.exp_log hx]
  have he : B I T j x = residue j (jet (arch (K I) I.D.q T)) (Real.log x / T) := by
    have hB := B_eq I ht hK j (Real.log x / T)
    rwa [hxe] at hB
  rw [he]
  refine le_trans (residue_le hb j (Real.log x / T)) (le_of_eq ?_)
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < T)]

end QuadraticTwists.DiffTrace.JetBound
