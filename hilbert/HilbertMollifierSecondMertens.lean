import HilbertMollifierPrimePrefix

/-! §28, lines 6483–6485. Integrate in log coordinates from log 2,
retaining the endpoint at X and all multiplicities of equal prime norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem reciprocal_square_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Icc a b, (t^2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x => -x⁻¹) ((t^2)⁻¹) t := by
    rw [Set.uIcc_of_le hab] at ht
    simpa using (hasDerivAt_inv (ha.trans_le ht.1).ne').neg
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne'
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

def mertensStep (j : Places S X) :=
  (Set.Icc (log (normP j)) (log X)).indicator
    (fun t => log (normP j) / normP j * (t^2)⁻¹)

theorem mertensStep_integral (j : Places S X) :
    (∫ t in Set.Icc (log 2) (log X), mertensStep j t) =
      1/normP j - log (normP j) / normP j * (log X)⁻¹ := by
  have hp := normP_lower j
  have hj : normP j ≤ X := j.property.2.2.2
  have hpos : 0 < normP j := by linarith
  have hl := log_pos (show 1 < normP j by linarith)
  rw [mertensStep,setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (log_le_log (by norm_num) hp) le_rfl),
    integral_const_mul,reciprocal_square_integral hl (log_le_log hpos hj),mul_sub]
  congr 1
  field_simp; ring

theorem second_mertens_centered (S : Set (Ideal (𝓞 F))) {M : ℝ} (hx : 2 ≤ X)
    (hm : ∀ Y, 2 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    |(∑ j : Places S X, 1/normP j) - log (log X) - (1 - log (log 2))| ≤ M / log 2 := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hx' := log_le_log (by norm_num) hx
  have hpos := hl.trans_le hx'
  have hi : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc (log 2) (log X)) :=
    (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hl.trans_le ht.1).ne'
  have hj (j : Places S X) (_ : j ∈ univ) :
      Integrable (mertensStep j) (volume.restrict (Set.Icc (log 2) (log X))) := by
    exact ((continuousOn_const.mul hi).integrableOn_Icc).indicator measurableSet_Icc
  have ht : Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Set.Icc (log 2) (log X))) :=
    (continuousOn_id.inv₀ fun t ht => (hl.trans_le ht.1).ne').integrableOn_Icc
  have he := norm_integral_le_of_norm_le
    (f:=fun t => (∑ j : Places S X, mertensStep j t) - t⁻¹)
    (μ:=volume.restrict (Set.Icc (log 2) (log X)))
    (g:=fun t => M * (t^2)⁻¹) (hi.integrableOn_Icc.const_mul M)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t hu => by
      dsimp only
      have ht' := hl.trans_le hu.1
      have eq (j : Places S X) : mertensStep j t = primeStep j t * (t^2)⁻¹ := by
        simp only [mertensStep,primeStep,Set.indicator]
        split <;> simp
      simp_rw [eq]
      rw [← sum_mul,← idealPrimePrefix_eq S (by linarith) hu.2,Real.norm_eq_abs,
        show t⁻¹ = t * (t^2)⁻¹ by field_simp; ring,← sub_mul,abs_mul,
        abs_of_nonneg (show 0 ≤ (t^2)⁻¹ by positivity)]
      have h := hm (exp t) ((log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp hu.1)
        ((le_log_iff_exp_le (by linarith : 0 < X)).mp hu.2)
      rw [log_exp] at h
      exact mul_le_mul_of_nonneg_right h (by positivity)))
  have hid : (∫ t in Set.Icc (log 2) (log X), t⁻¹) = log (log X) - log (log 2) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx',
      integral_inv_of_pos hl hpos,log_div hpos.ne' hl.ne']
  rw [integral_sub (integrable_finset_sum _ hj) ht,integral_finset_sum _ hj,hid,
    Real.norm_eq_abs,integral_const_mul,reciprocal_square_integral hl hx'] at he
  simp_rw [mertensStep_integral] at he
  rw [sum_sub_distrib,← sum_mul] at he
  have hb := mul_le_mul_of_nonneg_right (hm X hx le_rfl) (inv_nonneg.mpr hpos.le)
  unfold idealPrimePrefix at hb
  rw [← abs_of_pos (inv_pos.mpr hpos),← abs_mul,abs_of_pos (inv_pos.mpr hpos),
    sub_mul,mul_inv_cancel₀ hpos.ne'] at hb
  rw [div_eq_mul_inv]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp he).2,(abs_le.mp hb).2]⟩

theorem second_mertens_excluded (hS : S.Finite) {M : ℝ}
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (hx : 2 ≤ X) :
    |(∑ j : Places S X, 1/normP j) - log (log X)| ≤
      (max M (log 2) + hS.toFinset.card) / log 2 + |1 - log (log 2)| := by
  have h := second_mertens_centered S hx (fun Y hy _ =>
    prime_prefix_uniform hS hm Y (by linarith))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,neg_abs_le (1-log (log 2))],
    by linarith [(abs_le.mp h).2,le_abs_self (1-log (log 2))]⟩

end QuadraticTwists.Hilbert.Hecke
