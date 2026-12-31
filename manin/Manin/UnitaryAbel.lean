import Manin.UnitaryPrimeWindow
import Manin.UnitaryError
import Mathlib.NumberTheory.AbelSummation

/-! §19. Abel summation for reciprocal weights on arbitrary subsets of the
positive integers, with the contribution at the moving endpoint removed. -/

namespace Manin

open Filter Topology MeasureTheory Real
open scoped Classical

private noncomputable def coeff (P : Set ℕ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ∈ P then 1 else 0

private noncomputable def closedSum (P : Set ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * coeff P n

private theorem count_filter (P : Set ℕ) (x : ℝ) :
    ((Finset.Icc 0 ⌊x⌋₊).filter (fun n => 1 ≤ n ∧ n ∈ P)) =
      ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ P)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
  tauto

private theorem count_partial (P : Set ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coeff P n) = unitaryCount P x := by
  simp only [coeff, ← Finset.sum_filter, count_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, unitaryCount]

private theorem inverse_integrable (x : ℝ) :
    IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc 2 x) := by
  rw [deriv_inv']
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht' : t ≠ 0 := by linarith [ht.1]
  exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ ht')).neg).continuousWithinAt

private theorem abel_closed (P : Set ℕ) {x : ℝ} (hx : 2 ≤ x) :
    closedSum P x = unitaryCount P x / x - unitaryCount P 2 / 2 +
      (∫ t in Set.Ioc (2 : ℝ) x, unitaryCount P t / t ^ 2) + closedSum P 2 := by
  have h := sum_mul_eq_sub_sub_integral_mul (coeff P) (f := fun t : ℝ => t⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2) hx
    (fun t ht => (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).differentiableAt)
    (inverse_integrable x)
  have hs : Finset.Icc 0 ⌊(2 : ℝ)⌋₊ ⊆ Finset.Icc 0 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hx)
  have hd : Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊(2 : ℝ)⌋₊ = Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have he (t : ℝ) : deriv (fun u : ℝ => u⁻¹) t * unitaryCount P t =
      -(unitaryCount P t / t ^ 2) := by
    rw [deriv_inv, neg_mul, div_eq_mul_inv, mul_comm]
  simp only [count_partial, he, integral_neg, sub_neg_eq_add] at h
  unfold closedSum
  rw [← Finset.sum_sdiff hs, hd, h, div_eq_mul_inv, div_eq_mul_inv (unitaryCount P 2)]
  ring

private theorem main_continuous (δ x : ℝ) :
    ContinuousOn (fun t => δ * (t / log t) / t ^ 2) (Set.Icc 2 x) := by
  intro t ht
  have ht' : t ≠ 0 := by linarith [ht.1]
  have hl : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  exact (continuousAt_const.mul (continuousAt_id.div (Real.continuousAt_log ht') hl)
    |>.div (continuousAt_id.pow 2) (pow_ne_zero _ ht')).continuousWithinAt

private theorem main_integral (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in Set.Ioc (2 : ℝ) x, δ * (t / log t) / t ^ 2) =
      δ * (log (log x) - log (log 2)) := by
  have hd (t : ℝ) (ht : 2 ≤ t) :
      HasDerivAt (fun u => δ * log (log u)) (δ * (t / log t) / t ^ 2) t := by
    have ht' : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine (((Real.hasDerivAt_log ht').log hl).const_mul δ).congr_deriv ?_
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le hx, mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t ((Set.uIcc_of_le hx) ▸ ht : t ∈ Set.Icc 2 x).1) ?_
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  exact main_continuous δ x

private theorem error_integral (P : Set ℕ) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in Set.Ioc (2 : ℝ) x, (unitaryCount P t - δ * (t / log t)) / t ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, unitaryCount P t / t ^ 2) -
        δ * (log (log x) - log (log 2)) := by
  have hi : IntegrableOn (fun t => unitaryCount P t / t ^ 2) (Set.Icc 2 x) := by
    have h := integrableOn_mul_sum_Icc (coeff P) (m := 0)
      (by norm_num : (0 : ℝ) ≤ 2) (inverse_integrable x)
    simp only [deriv_inv, count_partial, neg_mul] at h
    simpa only [neg_neg, div_eq_mul_inv, mul_comm] using h.integrable.neg'
  have hj : IntegrableOn (fun t => δ * (t / log t) / t ^ 2) (Set.Icc 2 x) := by
    exact (main_continuous δ x).integrableOn_Icc
  simp_rw [sub_div]
  rw [integral_sub (hi.mono_set Set.Ioc_subset_Icc_self)
    (hj.mono_set Set.Ioc_subset_Icc_self), main_integral δ hx]

private theorem closed_limit {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ) :
    ∃ C : ℝ, Tendsto (fun x : ℝ => closedSum P x - δ * log (log x)) atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := unitary_error_limit h
  let b := closedSum P 2 - unitaryCount P 2 / 2 - δ * log (log 2)
  refine ⟨0 + c + b, ((unitary_count_div_top h).add hc |>.add_const b).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  dsimp only [b]
  rw [abel_closed P hx, error_integral P δ hx]
  ring

private theorem boundary_zero (P : Set ℕ) :
    Tendsto (fun x : ℝ => closedSum P x - ∑ n ∈ unitaryPrimesBelow P x, (n : ℝ)⁻¹) atTop (𝓝 0) := by
  have hb : ∀ᶠ x : ℝ in atTop,
      closedSum P x - (∑ n ∈ unitaryPrimesBelow P x, (n : ℝ)⁻¹) ∈ Set.Icc (0 : ℝ) x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    obtain ⟨d, hd, he, hj, hu⟩ := unitary_boundary P x
    have hc : (d.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hd).trans (by simp)
    have hs : (∑ n ∈ d, (n : ℝ)⁻¹) = d.card * x⁻¹ := by
      rw [Finset.sum_congr rfl (g := fun _ => x⁻¹) (fun n hn => congrArg Inv.inv (he n hn)),
        Finset.sum_const, nsmul_eq_mul]
    simp only [closedSum, coeff, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      count_filter, hu, Finset.sum_union hj, hs, add_sub_cancel_left]
    exact ⟨by positivity, mul_le_of_le_one_left (by positivity) hc⟩
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) tendsto_inv_atTop_zero

theorem unitary_reciprocal_limit {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ) :
    ∃ C : ℝ, Tendsto (fun x : ℝ => (∑ p ∈ unitaryPrimesBelow P x, (p : ℝ)⁻¹) -
      δ * Real.log (Real.log x)) atTop (𝓝 C) := by
  obtain ⟨C, hC⟩ := closed_limit h
  refine ⟨C, ?_⟩
  simpa only [sub_zero, sub_sub_sub_cancel_left] using hC.sub (boundary_zero P)

end Manin
