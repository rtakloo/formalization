import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Lemma 3.3, Step 1. Partial summation for arbitrary real norms.
The arithmetic asymptotic for the unweighted character sum is an input. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P : Type*} [DecidableEq P] {N : P → ℝ} {W : ℝ → Finset P}
  {χ : P → ℂ} {ρ : ℂ} {a b : ℝ}

/-- Integrate the individual summand beginning at its threshold. -/
theorem integral_ideal_kernel (c : ℂ) (t r : ℝ) (hab : a ≤ b) (hr : r ≤ b) :
    (∫ s in Icc a b, (Ici r).indicator (fun s => c / (Real.exp (t+s) : ℂ)) s) =
    c / (Real.exp (t + max a r) : ℂ) - c / (Real.exp (t + b) : ℂ) := by
  have hi : Icc a b ∩ Ici r = Icc (max a r) b := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
    tauto
  have he (s : ℝ) : c / (Real.exp (t+s) : ℂ) =
      (c * (Real.exp (-t) : ℂ)) * (Real.exp (-s) : ℂ) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_add, Real.exp_add,
      Complex.ofReal_mul, mul_assoc]
  rw [setIntegral_indicator measurableSet_Ici, hi]
  simp_rw [he]
  rw [integral_const_mul, integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (max_le hab hr), intervalIntegral.integral_comp_neg,
    integral_exp, Complex.ofReal_sub, mul_sub]

/-- The normalized counting sum integrates to the half-open weighted sum
with the two boundary terms subtracted. -/
theorem ideal_partial_summation (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (χ : P → ℂ) (hab : a ≤ b) (t : ℝ) :
    let F := fun s : ℝ => (∑ i ∈ W (Real.exp (t+s)), χ i) / (Real.exp (t+s) : ℂ)
    IntegrableOn F (Icc a b) ∧
    (∫ s in Icc a b, F s) + F b =
      (∑ i ∈ W (Real.exp (t+b)) \ W (Real.exp (t+a)), χ i / (N i : ℂ)) + F a := by
  intro F
  let S (s : ℝ) := W (Real.exp (t+s))
  let r (i : P) := Real.log (N i) - t
  let G (i : P) := (Ici (r i)).indicator (fun s => χ i / (Real.exp (t+s) : ℂ))
  have hm (i : P) (s : ℝ) : i ∈ S s ↔ r i ≤ s := by
    rw [show S s = W (Real.exp (t+s)) from rfl, hW,
      ← Real.log_le_iff_le_exp (zero_lt_one.trans_le (hN i)), add_comm t, ← sub_le_iff_le_add]
  have hsub (s : ℝ) (hs : s ≤ b) : S s ⊆ S b :=
    fun i hi => (hm i b).mpr (((hm i s).mp hi).trans hs)
  have hg (i : P) : IntegrableOn (G i) (Icc a b) := by
    have hc : Continuous (fun s => χ i / (Real.exp (t+s) : ℂ)) :=
      continuous_const.div (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.add continuous_id)))
        (fun s => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
  have he : EqOn F (fun s => ∑ i ∈ S b, G i s) (Icc a b) := by
    intro s hs
    have hfilter : (S b).filter (fun i => r i ≤ s) = S s := by
      ext i
      rw [Finset.mem_filter, ← hm]
      exact and_iff_right_of_imp fun h => hsub s hs.2 h
    change (∑ i ∈ S s, χ i) / (Real.exp (t+s) : ℂ) = _
    rw [Finset.sum_div, ← hfilter, Finset.sum_filter]
    simp only [G, Set.indicator, Set.mem_Ici]
  constructor
  · exact (integrable_finset_sum (S b) (fun i _ => hg i)).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (he hs).symm)
  rw [setIntegral_congr_fun measurableSet_Icc he, integral_finset_sum (S b) (fun i _ => hg i)]
  let H (i : P) := (∫ s in Icc a b, G i s) + χ i / (Real.exp (t+b) : ℂ)
  have hH (i : P) (hi : i ∈ S b) : H i = χ i / (Real.exp (t + max a (r i)) : ℂ) := by
    unfold H G
    rw [integral_ideal_kernel _ _ _ hab ((hm i b).mp hi), sub_add_cancel]
  have hsmall : (∑ i ∈ S a, H i) = F a := by
    unfold F
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hH i (hsub a hab hi), max_eq_left ((hm i a).mp hi)]
  have hlarge : (∑ i ∈ S b \ S a, H i) = ∑ i ∈ S b \ S a, χ i / (N i : ℂ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hi
    rw [hH i hb, max_eq_right (le_of_not_ge (mt (hm i a).mpr ha))]
    simp only [r, add_sub_cancel, Real.exp_log (zero_lt_one.trans_le (hN i))]
  change _ + ((∑ i ∈ S b, χ i) / (Real.exp (t+b) : ℂ)) = _
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sdiff (hsub a hab)]
  exact congrArg₂ (· + ·) hlarge hsmall

theorem tendsto_ideal_interval (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hχ : Tendsto (fun X : ℝ => (∑ i ∈ W X, χ i) / (X : ℂ)) atTop (𝓝 ρ))
    (hab : a ≤ b) :
    Tendsto (fun t : ℝ => ∑ i ∈ W (Real.exp (t+b)) \ W (Real.exp (t+a)), χ i / (N i : ℂ))
      atTop (𝓝 (ρ * ((b-a : ℝ) : ℂ))) := by
  let F (t s : ℝ) := (∑ i ∈ W (Real.exp (t+s)), χ i) / (Real.exp (t+s) : ℂ)
  have hl (s : ℝ) : Tendsto (fun t => F t s) atTop (𝓝 ρ) :=
    hχ.comp (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))
  have ht : Tendsto (fun t => ∫ s in Icc a b, F t s) atTop (𝓝 (∫ _ in Icc a b, ρ)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun t => (ideal_partial_summation hN hW χ hab t).1.aestronglyMeasurable
    · obtain ⟨R,hR⟩ := eventually_atTop.1
        (hχ.norm.eventually (gt_mem_nhds (lt_add_one ‖ρ‖)))
      refine ⟨‖ρ‖ + 1, ?_⟩
      filter_upwards [(Real.tendsto_exp_atTop.comp
        (tendsto_atTop_add_const_right atTop a tendsto_id)).eventually (eventually_ge_atTop R)]
        with t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact le_of_lt (hR _ (le_trans ht (Real.exp_le_exp.mpr (add_le_add_left hs.1 t))))
    · exact Eventually.of_forall hl
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, Complex.real_smul, mul_comm] at ht
  have h := (ht.add (hl b)).sub (hl a)
  rw [add_sub_cancel_right] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  exact sub_eq_of_eq_add (ideal_partial_summation hN hW χ hab t).2

end Manin
