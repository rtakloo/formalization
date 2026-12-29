import HilbertMollifierMarked
import HilbertMollifierPrimeIntegral

/-! §28, lines 6563–6569. Integrate the same prefix with the extra
factor exp(-t) to bound the correction sum without a second prime
estimate. Combine with the weighted integral and the local reduction. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def dampedStep (j : Places S X) :=
  (Set.Icc (log (normP j)) (log X)).indicator
    (fun t => log (normP j) / normP j * exp (-t))

theorem dampedStep_integral (j : Places S X) :
    (∫ t in Set.Icc 0 (log X), dampedStep j t) =
      log (normP j) / normP j ^ 2 - log (normP j) / normP j * exp (-log X) := by
  have hp : 1 ≤ normP j := by linarith [normP_lower j]
  have hj : normP j ≤ X := j.property.2.2.2
  have hpos : 0 < normP j := by linarith
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (log (normP j)) (log X)) :
      HasDerivAt (fun x => -exp (-x)) (exp (-t)) t := by
    apply (hasDerivAt_id' t).neg.exp.neg.congr_deriv
    ring
  have hi : IntervalIntegrable (fun t => exp (-t)) volume (log (normP j)) (log X) :=
    (by fun_prop : Continuous (fun t : ℝ => exp (-t))).intervalIntegrable _ _
  rw [dampedStep,setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (log_nonneg hp) le_rfl),
    integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (log_le_log hpos hj),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,exp_neg (log (normP j)),exp_log hpos]
  ring

theorem prime_decay_bound (S : Set (Ideal (𝓞 F))) {M : ℝ}
    (hx : 1 ≤ X) (hm : ∀ Y, 1 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    (∑ j : Places S X, log (normP j) / normP j ^ 2) ≤ M + 1 := by
  let g := fun t : ℝ => (t+M) * exp (-t)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 (log X)) :
      HasDerivAt (fun x => -(x+M+1)*exp (-x)) (g t) t := by
    apply ((((hasDerivAt_id' t).add_const M).add_const 1).neg.mul
      (hasDerivAt_id' t).neg.exp).congr_deriv
    unfold g
    ring
  have h0 := log_nonneg hx
  have hi (j : Places S X) (_ : j ∈ univ) :
      Integrable (dampedStep j) (volume.restrict (Set.Icc 0 (log X))) := by
    have hc : Continuous (fun t : ℝ => log (normP j) / normP j * exp (-t)) := by fun_prop
    exact (hc.integrableOn_Icc).indicator measurableSet_Icc
  have he : (∫ t in Set.Icc 0 (log X), ∑ j : Places S X, dampedStep j t) ≤
      ∫ t in Set.Icc 0 (log X), g t := by
    refine setIntegral_mono_on (integrable_finset_sum _ hi) hg.integrableOn_Icc
      measurableSet_Icc ?_
    intro t ht
    have eq (j : Places S X) : dampedStep j t = primeStep j t * exp (-t) := by
      simp only [dampedStep,primeStep,Set.indicator]
      split <;> simp
    simp_rw [eq]
    rw [← sum_mul,← idealPrimePrefix_eq S hx ht.2]
    have h := (abs_le.mp (hm (exp t) (one_le_exp_iff.mpr ht.1)
      ((le_log_iff_exp_le (by linarith : 0 < X)).mp ht.2))).2
    rw [log_exp] at h
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hg.intervalIntegrable 0 (log X))
  rw [intervalIntegral.integral_of_le h0,← integral_Icc_eq_integral_Ioc] at hi'
  rw [integral_finset_sum _ hi,hi'] at he
  simp_rw [dampedStep_integral] at he
  rw [sum_sub_distrib,← sum_mul] at he
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp (hm X hx le_rfl)).2 (exp_pos (-log X)).le
  unfold idealPrimePrefix at hb
  simp only [neg_zero,exp_zero,mul_one] at he
  linarith only [he,hb,exp_pos (-log X)]

theorem marked_estimate (S : Set (Ideal (𝓞 F))) {κ E M : ℝ} (hx : 1 ≤ X) (hk : 0 ≤ κ)
    (hh : ∀ Y, 1 ≤ Y → Y ≤ X → |idealHarmonic S Y - κ * log Y| ≤ E)
    (hm : ∀ Y, 1 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    |logTerm (normP (S:=S) (X:=X)) X - κ * (log X)^2| ≤
      8 * (κ * log X + E) * (M + 1) + 2 * E * (log X + M) + κ * (2 * M * log X) := by
  have hE := (abs_nonneg _).trans (hh X hx le_rfl)
  have hl := log_nonneg hx
  have hp : idealPrimePrefix S X ≤ log X + M := by linarith [(abs_le.mp (hm X hx le_rfl)).2]
  have ha := (marked_prime_reduction S X hk hh).trans
    (add_le_add (mul_le_mul_of_nonneg_left (prime_decay_bound S hx hm)
      (show 0 ≤ 8 * (κ * log X + E) by positivity))
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * E by positivity)))
  have hb := mul_le_mul_of_nonneg_left (weighted_ideal_prime_sum S hx hm) hk
  rw [← abs_of_nonneg hk,← abs_mul,abs_of_nonneg hk] at hb
  refine le_trans ?_ (add_le_add ha hb)
  refine le_trans ?_ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

end QuadraticTwists.Hilbert.Hecke
