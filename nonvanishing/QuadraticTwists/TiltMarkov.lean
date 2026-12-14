import QuadraticTwists.TypicalBase

/-! # Polynomial tilt and the exceptional mass in Lemma 10.1 -/
noncomputable section
namespace QuadraticTwists.Typical
open Real Finset

/-- The second term controls the other sign of the polynomial base. -/
theorem amp_le {d : ℕ} (hd : 0 < d) (s : ℝ) :
    (amp d s)^2 ≤ Real.exp (2*s) + Real.exp (-4*(d:ℝ))*Real.exp ((-2)*s) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [amp,← sq_abs,abs_pow]
  rcases le_total 0 (1+s/d) with h|h
  · rw [abs_of_nonneg h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hu : 1+s/d ≤ exp (s/d) := by linarith [Real.add_one_le_exp (s/d)]
    apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ h hu d) 2).trans_eq
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne',sq,← exp_add,two_mul]
  · rw [abs_of_nonpos h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hu : -(1+s/d) ≤ exp (-2-s/d) := by linarith [Real.add_one_le_exp (-2-s/d)]
    apply (pow_le_pow_left₀ (pow_nonneg (neg_nonneg.mpr h) d)
      (pow_le_pow_left₀ (neg_nonneg.mpr h) hu d) 2).trans_eq
    rw [← Real.exp_nat_mul,mul_sub,mul_div_cancel₀ _ hp.ne',sq,← exp_add,← exp_add]
    congr 1
    ring

/-- A lower bound valid uniformly on the interval |s| ≤ U. -/
theorem amp_lower {d : ℕ} {U s : ℝ} (hu : 0 < U) (hd : 2*U ≤ (d:ℝ)) (hs : |s| ≤ U) :
    exp (-2*U) ≤ amp d s := by
  have hp : 0 < (d:ℝ) := by linarith
  let x := 2*U/d
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one hp).mpr hd
  have hu' : exp (-x) ≤ 1-x/2 := by
    rw [exp_neg,← one_div]
    calc
      _ ≤ 1/(1+x) := one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.add_one_le_exp x])
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hb : 1-x/2 ≤ 1+s/d := by
    rw [show 1-x/2 = 1+(-U)/d by unfold x; ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_le.mp hs).1 hp.le)
  have he := pow_le_pow_left₀ (exp_pos _).le (hu'.trans hb) d
  rw [← Real.exp_nat_mul, mul_neg,show (d:ℝ)*x = 2*U by
    exact mul_div_cancel₀ _ hp.ne',← neg_mul] at he
  exact he

/-- A finite two-threshold Markov estimate. No independence is needed. -/
theorem exceptional_bound {n d : ℕ} (μ : Law n) (s f : Fin n → ℝ) {U : ℝ} (V : ℝ)
    (hu : 0 < U) (hd : 2*U ≤ (d:ℝ)) :
    μ.mass (univ.filter fun i => exp V < |f i|) ≤
      μ.avg (fun i => (s i)^2) / U^2 +
      μ.avg (fun i => (f i)^2 * (amp d (s i))^2) / exp (2*V-4*U) := by
  rw [Law.mass,sum_filter,Law.avg,Law.avg,Finset.sum_div,Finset.sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi := μ.nonneg i
  split
  · rename_i hf
    by_cases hs : |s i| ≤ U
    · have h₁ := pow_le_pow_left₀ (exp_pos _).le hf.le 2
      rw [sq_abs] at h₁
      have h₂ := pow_le_pow_left₀ (exp_pos _).le (amp_lower hu hd hs) 2
      have hle : exp (2*V-4*U) ≤ (f i)^2 * (amp d (s i))^2 := by
        apply le_trans _ (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _))
        rw [sq,sq,← exp_add,← exp_add,← exp_add]
        exact le_of_eq (congrArg exp (by ring))
      apply le_add_of_nonneg_of_le (by positivity)
      exact (le_div_iff₀ (exp_pos _)).mpr (mul_le_mul_of_nonneg_left hle hi)
    · have hh := pow_le_pow_left₀ hu.le (le_of_not_ge hs) 2
      rw [sq_abs] at hh
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hh hi)
  · positivity

theorem exceptional_le {n d : ℕ} (μ : Law n) (s f : Fin n → ℝ) {R t : ℝ}
    (hr : 1 ≤ R) (ht : 0 < t) (ht' : t < 1) (hd : 4*R ≤ (d:ℝ)) :
    μ.mass (univ.filter fun i => Real.exp ((3/2+4*t)*R) < |f i|) ≤
      μ.avg (fun i => (s i)^2) / (t*R)^2 +
      μ.avg (fun i => (f i)^2 * (amp d (s i))^2) / Real.exp ((3+4*t)*R) := by
  have hr' := zero_lt_one.trans_le hr
  have h := exceptional_bound (d := d) μ s f ((3/2+4*t)*R)
    (show 0 < t*R by positivity) (by nlinarith)
  rwa [show 2*((3/2+4*t)*R)-4*(t*R) = (3+4*t)*R by ring] at h

end QuadraticTwists.Typical
