import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith

/-! Example 9.3. Volume of a simplex cut from the positive orthant
by a bound on the sum of the coordinates, including dimension zero. -/
namespace Manin
open MeasureTheory Set

theorem biquad_simplex_slice (n : ℕ) (t : ℝ) :
    (volume : Measure (Fin (n+1) → ℝ)) {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ t} =
      ∫⁻ a in Icc (0 : ℝ) t, (volume : Measure (Fin n → ℝ))
        {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ t-a} := by
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Icc 0 t ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j ≤ t-p.1}
  have hS : MeasurableSet S := by
    have hu : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, 0 ≤ p.2 j} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
        ((measurable_pi_apply j).comp measurable_snd)
    have hv : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ j, p.2 j ≤ t-p.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact (measurable_fst measurableSet_Icc).inter (hu.inter hv)
  have he : {x : Fin (n+1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ t} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' S := by
    ext x
    change ((∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ t) ↔
      (0 ≤ x 0 ∧ x 0 ≤ t) ∧ (∀ j : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove j)) ∧
        (∑ j : Fin n, x ((0 : Fin (n+1)).succAbove j)) ≤ t-x 0
    rw [Fin.forall_iff_succ,Fin.sum_univ_succ]
    simp only [Fin.zero_succAbove]
    constructor
    · rintro ⟨⟨h0,h⟩,hs⟩
      have hn : 0 ≤ ∑ j : Fin n, x j.succ := Finset.sum_nonneg fun j _ => h j
      exact ⟨⟨h0,by linarith only [hs,hn]⟩,h,by linarith only [hs]⟩
    · rintro ⟨⟨h0,_⟩,h,hs⟩
      exact ⟨⟨h0,h⟩,by linarith only [hs]⟩
  rw [he,(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).measure_preimage_equiv,
    Measure.volume_eq_prod,Measure.prod_apply hS,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ Icc 0 t
  · simp only [indicator_of_mem ha,S,preimage_setOf_eq,ha,true_and]
  · simp only [indicator_of_not_mem ha,S,preimage_setOf_eq,ha,false_and,setOf_false,measure_empty]

theorem biquad_simplex_integral (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ a in Icc (0 : ℝ) t, ENNReal.ofReal ((t-a)^n / (n.factorial : ℝ))) =
      ENNReal.ofReal (t^(n+1) / ((n+1).factorial : ℝ)) := by
  have hc : Continuous (fun a : ℝ => (t-a)^n / (n.factorial : ℝ)) := by fun_prop
  have hp : ∀ᵐ a ∂(volume.restrict (Icc 0 t)), 0 ≤ (t-a)^n / (n.factorial : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono fun a ha =>
      div_nonneg (pow_nonneg (sub_nonneg.mpr ha.2) n) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hp,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left (fun a => a^n) t,
    sub_self,sub_zero,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,div_div,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem biquad_simplex_volume (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (Fin n → ℝ)) {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ t} =
      ENNReal.ofReal (t^n / (n.factorial : ℝ)) := by
  induction n generalizing t with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),Measure.dirac_apply_of_mem]
    · simp
    · exact ⟨fun _ => le_rfl,by simpa using ht⟩
  | succ n ih =>
    rw [biquad_simplex_slice,← biquad_simplex_integral n ht]
    exact setLIntegral_congr_fun measurableSet_Icc
      (Filter.Eventually.of_forall fun a ha => ih (sub_nonneg.mpr ha.2))

theorem biquad_simplex (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).real {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} =
      1 / (n.factorial : ℝ) := by
  rw [measureReal_def,biquad_simplex_volume n zero_le_one,one_pow,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (Nat.cast_nonneg _))]

end Manin
