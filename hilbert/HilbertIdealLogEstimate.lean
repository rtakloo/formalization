import HilbertMollifierReciprocal

/-! §28, lines 6475–6483 and 6595–6622. Partial summation for the log
norms of ideals. Integrating the counting function in log coordinates
keeps all ideals of the same norm and includes the right endpoint. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem ideal_log_deficit (S : Set (Ideal (𝓞 F))) (hx : 1 ≤ X) :
    ((awayIdeals S X).card : ℝ) * log X -
      (∑ a ∈ awayIdeals S X, log (Ideal.absNorm a:ℝ)) =
      ∫ t in Set.Icc 0 (log X), ((awayIdeals S (exp t)).card : ℝ) := by
  let g := fun a : Ideal (𝓞 F) =>
    (Set.Icc (log (Ideal.absNorm a)) (log X)).indicator (fun _ : ℝ => (1:ℝ))
  have hi (a : Ideal (𝓞 F)) (_ : a ∈ awayIdeals S X) :
      Integrable (g a) (volume.restrict (Set.Icc 0 (log X))) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have he (a : Ideal (𝓞 F)) (ha : a ∈ awayIdeals S X) :
      (∫ t in Set.Icc 0 (log X), g a t) = log X - log (Ideal.absNorm a) := by
    obtain ⟨hn,hu,_⟩ := (awayIdeals_mem _).mp ha
    have hp : 1 ≤ (Ideal.absNorm a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
    unfold g
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc (log_nonneg hp) le_rfl),
      setIntegral_const,volume_real_Icc_of_le (log_le_log (by linarith) hu),smul_eq_mul,mul_one]
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,← sum_congr rfl he,
    ← integral_finset_sum _ hi]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have eq := congrArg (fun x => x * exp t) (reciprocalStep_sum S hx ht.2)
  dsimp only at eq
  rw [sum_mul,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at eq
  refine (sum_congr rfl ?_).trans eq
  intro a _
  simp only [g,reciprocalStep,Set.indicator]
  split
  · rw [← exp_add,neg_add_cancel,exp_zero]
  · rw [zero_mul]

theorem ideal_log_estimate {κ C δ : ℝ} (hk : 0 < κ) (hc : 0 ≤ C) (hd : 0 < δ)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals S Y).card : ℝ) - κ*Y| ≤ C*Y^(1-δ))
    (hx : 1 ≤ X) :
    |(∑ a ∈ awayIdeals S X, log (Ideal.absNorm a:ℝ)) - κ*X*log X| ≤ (κ+C+C/δ)*X := by
  have hl := log_nonneg hx
  have hp := zero_lt_one.trans_le hx
  have hu (Y : ℝ) (hy : 1 ≤ Y) : ((awayIdeals S Y).card : ℝ) ≤ (κ+C)*Y := by
    have he := (abs_le.mp (count Y hy)).2
    have h := mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hy
      (show 1-δ ≤ 1 by linarith)) hc
    linarith
  have h := norm_integral_le_of_norm_le
    (f:=fun t => ((awayIdeals S (exp t)).card : ℝ))
    (μ:=volume.restrict (Set.Icc 0 (log X))) (g:=fun t => (κ+C)*exp t)
    (continuous_exp.integrableOn_Icc.const_mul _)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by
      dsimp only
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hu _ (one_le_exp_iff.mpr ht.1)))
  rw [← ideal_log_deficit S hx,Real.norm_eq_abs,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
    integral_exp,exp_log hp,exp_zero] at h
  have endpoint : |((awayIdeals S X).card : ℝ) * log X - κ*X*log X| ≤ C/δ*X := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hl]
    refine (mul_le_mul (count X hx) (log_le_rpow_div hp.le hd) hl (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_assoc, ← rpow_add hp,sub_add_cancel,rpow_one]
    exact le_of_eq (by ring)
  rw [add_mul]
  refine (abs_sub_le _ (((awayIdeals S X).card : ℝ) * log X) _).trans (add_le_add ?_ endpoint)
  rw [abs_sub_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end QuadraticTwists.Hilbert.Hecke
