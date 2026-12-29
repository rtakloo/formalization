import HilbertIdealIndex
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! §28, lines 6476–6483. Partial summation on the actual nonzero ideals
away from S. For empty S and degree n ≥ 2 the input has the shape of
Sunley's theorem (Garcia–Lee, arXiv:2007.10313, Thm 5, (4), δ = 2/(n+1)).
The finite exclusion step is separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def awayIdeals (S : Set (Ideal (𝓞 F))) (Y : ℝ) : Finset (Ideal (𝓞 F)) :=
  (show {a : Ideal (𝓞 F) | a ≠ ⊥ ∧ (Ideal.absNorm a : ℝ) ≤ Y ∧ ∀ p ∈ S, ¬ p ∣ a}.Finite from
    (Ideal.finite_setOf_absNorm_le ⌊Y⌋₊).subset fun _ h => Nat.le_floor h.2.1).toFinset

theorem awayIdeals_mem (a : Ideal (𝓞 F)) :
    a ∈ awayIdeals S X ↔ a ≠ ⊥ ∧ (Ideal.absNorm a : ℝ) ≤ X ∧ ∀ p ∈ S, ¬ p ∣ a := by
  simp [awayIdeals]

def reciprocalStep (X : ℝ) (a : Ideal (𝓞 F)) :=
  (Set.Icc (log (Ideal.absNorm a)) (log X)).indicator (fun t => exp (-t))

theorem reciprocalStep_integral {a : Ideal (𝓞 F)} (ha : a ∈ awayIdeals S X) :
    (∫ t in Set.Icc 0 (log X), reciprocalStep X a t) =
      1 / (Ideal.absNorm a : ℝ) - exp (-log X) := by
  obtain ⟨hn,hx,_⟩ := (awayIdeals_mem _).mp ha
  have hp : 1 ≤ (Ideal.absNorm a : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (log (Ideal.absNorm a)) (log X)) :
      HasDerivAt (fun x => -exp (-x)) (exp (-t)) t := by
    apply (hasDerivAt_id' t).neg.exp.neg.congr_deriv
    ring
  have hi : IntervalIntegrable (fun t => exp (-t)) volume (log (Ideal.absNorm a)) (log X) :=
    (by fun_prop : Continuous (fun t : ℝ => exp (-t))).intervalIntegrable _ _
  rw [reciprocalStep,setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (log_nonneg hp) le_rfl),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (log_le_log (by linarith) hx),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,exp_neg (log (Ideal.absNorm a)),
    exp_log (by linarith : 0 < (Ideal.absNorm a : ℝ))]
  ring

theorem reciprocalStep_sum (S : Set (Ideal (𝓞 F))) (hx : 1 ≤ X) {t : ℝ} (ht : t ≤ log X) :
    (∑ a ∈ awayIdeals S X, reciprocalStep X a t) =
      ((awayIdeals S (exp t)).card : ℝ) * exp (-t) := by
  have hy := (le_log_iff_exp_le (by linarith : 0 < X)).mp ht
  have he : awayIdeals S (exp t) =
      (awayIdeals S X).filter (fun a => (Ideal.absNorm a : ℝ) ≤ exp t) := by
    ext a
    rw [mem_filter,awayIdeals_mem,awayIdeals_mem]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans hy,h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  rw [he,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hp : 0 < (Ideal.absNorm a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      ((awayIdeals_mem _).mp ha).1)
  simp [reciprocalStep,Set.indicator,ht,log_le_iff_le_exp hp]

theorem reciprocal_ideal_bound (S : Set (Ideal (𝓞 F))) {κ C δ : ℝ} (hx : 1 ≤ X)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → Y ≤ X →
      |((awayIdeals S Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ)) :
    |(∑ a ∈ awayIdeals S X, 1 / (Ideal.absNorm a : ℝ)) - κ * log X| ≤
      |κ| + C + C / δ := by
  have hl := log_nonneg hx
  have bound (t : ℝ) (ht : t ∈ Set.Icc 0 (log X)) :
      |((awayIdeals S (exp t)).card : ℝ) * exp (-t) - κ| ≤ C * exp (-δ*t) := by
    have h := mul_le_mul_of_nonneg_right
      (hcount _ (one_le_exp_iff.mpr ht.1)
        ((le_log_iff_exp_le (by linarith : 0 < X)).mp ht.2)) (exp_pos (-t)).le
    rw [← abs_of_pos (exp_pos (-t)),← abs_mul,sub_mul,mul_assoc,← exp_add,
      add_neg_cancel,exp_zero,mul_one,abs_of_pos (exp_pos (-t)),mul_assoc,
      ← Real.exp_mul,← exp_add,show t*(1-δ) + -t = -δ*t by ring] at h
    exact h
  let g := fun t : ℝ => C * exp (-δ*t)
  have hg : Continuous g := by unfold g; fun_prop
  have hder (t : ℝ) (_ : t ∈ Set.uIcc 0 (log X)) :
      HasDerivAt (fun x => -(C/δ)*exp (-δ*x)) (g t) t := by
    apply (((hasDerivAt_id' t).const_mul (-δ)).exp.const_mul (-(C/δ))).congr_deriv
    unfold g
    field_simp
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hg.intervalIntegrable 0 (log X))
  rw [intervalIntegral.integral_of_le hl,← integral_Icc_eq_integral_Ioc,mul_zero,exp_zero,
    mul_one] at hint
  have hg' : (∫ t in Set.Icc 0 (log X), g t) ≤ C/δ := by
    rw [hint]
    linarith [mul_nonneg (div_nonneg hc hd.le) (exp_pos (-δ * log X)).le]
  have hi (a : Ideal (𝓞 F)) (_ : a ∈ awayIdeals S X) :
      Integrable (reciprocalStep X a) (volume.restrict (Set.Icc 0 (log X))) := by
    exact ((by fun_prop : Continuous (fun t : ℝ => exp (-t))).integrableOn_Icc).indicator
      measurableSet_Icc
  have he := (norm_integral_le_of_norm_le
    (f:=fun t => (∑ a ∈ awayIdeals S X, reciprocalStep X a t) - κ)
    (μ:=volume.restrict (Set.Icc 0 (log X))) (g:=g) hg.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by
      dsimp only
      rw [Real.norm_eq_abs,reciprocalStep_sum S hx ht.2]
      exact bound t ht))).trans hg'
  rw [integral_sub (integrable_finset_sum _ hi) (integrable_const κ),
    integral_finset_sum _ hi,setIntegral_const,volume_real_Icc_of_le hl,sub_zero,
    smul_eq_mul,Real.norm_eq_abs] at he
  have eq := sum_congr (s₁:=awayIdeals S X) rfl (fun _ ha => reciprocalStep_integral ha)
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  have hb := bound (log X) ⟨hl,le_rfl⟩
  rw [exp_log (by linarith : 0 < X)] at hb
  have hb' := hb.trans (mul_le_of_le_one_right hc
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hl)))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp hb').1,neg_abs_le κ],
    by linarith [(abs_le.mp he).2,(abs_le.mp hb').2,le_abs_self κ]⟩

end QuadraticTwists.Hilbert.Hecke
