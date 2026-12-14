import QuadraticTwists.ScaledBound
import QuadraticTwists.Primary
import QuadraticTwists.Differencing
import QuadraticTwists.DivisorGrowth
import QuadraticTwists.FirstDerivative

/-! # Uniform square and fixed-pair leading estimates -/
noncomputable section
namespace QuadraticTwists.Arithmetic.DualFinal
open Filter Topology Real Sieve TraceError Lattice Scaled Poisson

variable {η ε : ℝ}

/-- In the square case the primary decomposition costs a small power of
the conductor, uniformly for all twists. -/
theorem square_main (hη : 0 < η) (he : 0 < ε) (H : MellinBounds.Inputs) :
    SquareMain η ε := by
  obtain ⟨C,hc,cf⟩ := firstDerivative
  let A : ℝ := 4096 * 4^⌈(4:ℝ)^(ε/2)⁻¹⌉₊
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨W,K₀,hW,hw⟩ := main_bound hc ha he differencing cf H Cost.divisorBound
  refine ⟨W,K₀,hW,?_⟩
  intro J hK R hr β hb
  have hq := conductor_ge J.D
  have hz := hr.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hl := period_le hq hr.2.1 hz
  have hf := square_factors (primary J.D) (show 0 < ε/2 by positivity)
  exact hw J J rfl hK (individual (Gauss.data J.D)) (individual (Gauss.data J.D))
    R hr.2.1 hr.2.2.2 hz (A * (J.D.q:ℝ)^(ε/2)) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hl (by positivity)) ha)
    hf β hb

/-- Common-period residues have a larger cost. Fixing the two twists
before choosing the constant and the threshold absorbs that cost. -/
theorem mixed_main (X Y : Twist) (he : 0 < ε) (H : MellinBounds.Inputs) :
    MixedMain X Y ε := by
  obtain ⟨C,hc,cf⟩ := firstDerivative
  let q : ℝ := Nat.lcm X.q Y.q
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.lcm_pos X.positive Y.positive)
  obtain ⟨W,K₀,hW,hw⟩ := main_bound hc (show 0 ≤ q^5 by positivity) he
    differencing cf H Cost.divisorBound
  obtain ⟨K₁,h₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/12)).eventually (eventually_ge_atTop (q^2)))
  refine ⟨W*q^(2/3:ℝ),max K₀ K₁,by positivity,?_⟩
  intro P hx hy hk R hr ht β hb
  have hperiod : TraceError.period P = q := by rw [TraceError.period,hx,hy]
  obtain ⟨hk₀,hk₁⟩ := max_le_iff.mp hk
  have hz := (MixedReduction.lengths P R ht (by rw [hperiod]; exact h₁ _ hk₁)).2
  have hl := zero_lt_one.trans_le (period_ge P)
  rw [Real.rpow_neg hl.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm] at ht
  have hz' := hz.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
    (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hh : TraceError.period P ^ 5 ≤ q^5 * K (left P)^(ε/2) := by
    rw [hperiod]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (weight_gt _).le (by positivity))
  refine (hw (left P) (Joint.second P) rfl hk₀ (MixedTrace.firstPeriod P)
    (MixedTrace.secondPeriod P) R hr ht hz' (TraceError.period P ^ 5) (by positivity) hh
    (mixed_factors _ _) β hb).trans_eq ?_
  rw [← hperiod]
  change W * _ * TraceError.period P^(2/3:ℝ) * _ = _
  ring

end QuadraticTwists.Arithmetic.DualFinal
