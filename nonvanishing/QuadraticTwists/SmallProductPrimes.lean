import QuadraticTwists.SmallProductDeleted

/-! # Theorem 20.3. Prime sums with polylogarithmic primitive conductor

We use Siegel–Walfisz in its standard reciprocal-weighted version.
For an arbitrary small positive θ, split the sum at exp((log K)^θ).
Mertens bounds the initial segment by θ log log K + O(1). The
Siegel–Walfisz constant on the remaining interval may depend on θ,
which is fixed before taking the limit. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology Finset TraceError Joint Joint.ShortGaussian
open QuadraticTwists.Exceptions DirichletCharacter

def realWeight {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) : ℝ := (χ p).re / p

theorem realWeight_abs {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) :
    |realWeight χ p| ≤ 1/(p:ℝ) := by
  rw [realWeight,abs_div,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _)) (Nat.cast_nonneg _)

/-- Standard Siegel–Walfisz for primitive characters with reciprocal weights.
This form follows by Abel summation from the unweighted bound
O_A(x / log² x) for the character sum over primes. -/
def SW : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
    ∀ z y : ℝ, 2 ≤ z → z ≤ y → (N:ℝ) ≤ (log z)^A →
      |∑ p ∈ primes y, realWeight χ p - ∑ p ∈ primes z, realWeight χ p| ≤ C/log z

theorem primitive_bound (E : PrimeEstimates) (sw : SW) {A θ : ℝ}
    (hA : 0 < A) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ᶠ k : ℝ in atTop,
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
      (N:ℝ) ≤ (log k)^A → ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ primes y, realWeight χ p| ≤ θ * B k + C := by
  obtain ⟨C,hC,h⟩ := sw (A/θ) (by positivity)
  obtain ⟨D,_,hd⟩ := Typical.reciprocals E
  refine ⟨D + C/log 2,?_⟩
  have ht := tendsto_exp_atTop.comp ((tendsto_rpow_atTop hθ).comp Real.tendsto_log_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with k hk hk'
  intro N _ χ hχ hn hq y hy
  let z := exp ((log k)^θ)
  change 2 ≤ z at hk
  have hL := log_pos hk'
  have hz : log z = (log k)^θ := log_exp _
  have hQ : (N:ℝ) ≤ (log z)^(A/θ) := by
    rw [hz,← Real.rpow_mul hL.le,mul_div_cancel₀ _ hθ.ne']
    exact hq
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  have hsmall (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ z) :
      |∑ p ∈ primes x, realWeight χ p| ≤ θ * B k + D := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => realWeight_abs χ p).trans ?_)
    have hl := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hd _ hx))
    have hu : log (log x) ≤ θ * B k := by
      refine (Real.log_le_log (log_pos (by linarith : 1 < x))
        (Real.log_le_log (by linarith) hx')).trans_eq ?_
      rw [hz,Real.log_rpow hL]
      rfl
    linarith
  rw [← add_assoc]
  rcases le_total y z with hyz|hzy
  · exact (hsmall y hy hyz).trans (le_add_of_nonneg_right (by positivity))
  have hb := (h χ hχ hn z y hk hzy hQ).trans (div_le_div_of_nonneg_left hC h2
    (Real.log_le_log (by norm_num) hk))
  have hs := hsmall z hk le_rfl
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
  linarith

/-- Uniform in the moving upper endpoint. -/
theorem primitive_limit (E : PrimeEstimates) (sw : SW) {A : ℝ} (hA : 0 < A)
    {k y : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hy : ∀ᶠ n in atTop, 2 ≤ y n)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (χ : ∀ n, DirichletCharacter ℂ (N n))
    (hχ : ∀ n, (χ n).IsPrimitive) (hn : ∀ n, χ n ≠ 1)
    (hq : ∀ᶠ n in atTop, (N n:ℝ) ≤ (log (k n))^A) :
    Tendsto (fun n => (∑ p ∈ primes (y n), realWeight (χ n) p) / B (k n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,h⟩ := primitive_bound E sw hA (half_pos hε)
  have hb := B_top.comp hk
  have hc := ((tendsto_const_nhds (x := C)).div_atTop hb).eventually_lt_const (half_pos hε)
  filter_upwards [hk.eventually h,hb.eventually (eventually_gt_atTop 0),hc,hy,hq]
    with n hx hB hC hy' hq'
  change 0 < B (k n) at hB
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hB]
  refine (div_le_div_of_nonneg_right (hx (χ n) (hχ n) (hn n) hq' _ hy') hB.le).trans_lt ?_
  rw [add_div,mul_div_cancel_right₀ _ hB.ne']
  exact (add_lt_add_left hC _).trans_eq (add_halves ε)

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
