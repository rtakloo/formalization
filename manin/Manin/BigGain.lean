import Manin.BigProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §10, equation (criticalmeasure). The extra metric factor in the
weighted local measure is one on critical first contacts. The other
first contacts have a uniform gain in the residue field size. -/
namespace Manin

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigGain (u : J → ℝ) : ℝ :=
  Real.exp (-(∑ j, bigSlack ℓ κ j * u j))

theorem big_gain_pos (u : J → ℝ) : 0 < bigGain ℓ κ u := Real.exp_pos _

theorem big_gain_zero : bigGain ℓ κ (0 : J → ℝ) = 1 := by simp [bigGain]

theorem continuous_bigGain : Continuous (bigGain ℓ κ) := by
  unfold bigGain
  fun_prop

theorem big_gain_product (u : J → ℝ) :
    bigGain ℓ κ u = ∏ j, (Real.exp (-u j)) ^ (bigSlack ℓ κ j) := by
  rw [bigGain,← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.exp_mul,neg_mul,mul_comm (u j)]

theorem big_gain_height (u : J → ℝ) :
    (Real.exp (∑ j, ℓ j * u j)) ^ (-bigA ℓ κ) =
      Real.exp (-(∑ j, κ j * u j)) * bigGain ℓ κ u := by
  rw [← Real.exp_mul,bigGain,← Real.exp_add]
  congr 1
  simp only [bigSlack,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem big_gain_le_one (hℓ : ∀ j, 0 < ℓ j) {u : J → ℝ} (hu : 0 ≤ u) :
    bigGain ℓ κ u ≤ 1 := by
  rw [bigGain,Real.exp_le_one_iff,neg_nonpos]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (bigSlack_nonneg κ hℓ j) (hu j)

variable [DecidableEq J]

theorem big_gain_axis (j : J) (t : ℝ) :
    bigGain ℓ κ (Pi.single j t) = Real.exp (-(bigSlack ℓ κ j * t)) := by
  rw [bigGain,Fintype.sum_eq_single j,Pi.single_eq_same]
  intro k hk
  rw [Pi.single_eq_of_ne hk,mul_zero]

theorem big_gain_critical (i : ↥(bigCritical ℓ κ)) (t : ℝ) :
    bigGain ℓ κ (Pi.single i.val t) = 1 := by
  rw [big_gain_axis,(bigSlack_zero_iff ℓ κ _).mpr i.property,zero_mul,neg_zero,Real.exp_zero]

theorem big_critical_contact (i : ↥(bigCritical ℓ κ)) (q : ℝ) :
    bigHeightProjection ℓ κ (Pi.single i.val (Real.log q)) = Pi.single i (Real.log q) ∧
      bigGain ℓ κ (Pi.single i.val (Real.log q)) = 1 :=
  ⟨big_projection_axis ℓ κ i _,big_gain_critical ℓ κ i _⟩

theorem big_gain_log (j : J) {q : ℝ} (hq : 0 < q) :
    bigGain ℓ κ (Pi.single j (Real.log q)) = q ^ (-bigSlack ℓ κ j) := by
  rw [big_gain_axis,Real.rpow_def_of_pos hq,mul_neg,mul_comm]

variable {ℓ}

theorem big_gain_uniform (hℓ : ∀ j, 0 < ℓ j) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 1 ≤ q → ∀ j ∉ bigCritical ℓ κ,
      bigGain ℓ κ (Pi.single j (Real.log q)) ≤ q ^ (-ε) ∧
      q⁻¹ * bigGain ℓ κ (Pi.single j (Real.log q)) ≤ q ^ (-(1+ε)) := by
  obtain ⟨δ,hδ,hgap⟩ := big_uniform_gap κ hℓ
  let ε := min δ 1
  refine ⟨ε,lt_min hδ zero_lt_one,min_le_right _ _,fun q hq j hj => ?_⟩
  have hp := zero_lt_one.trans_le hq
  have he : ε ≤ bigSlack ℓ κ j := (min_le_left _ _).trans (hgap j hj).1
  have hb : bigGain ℓ κ (Pi.single j (Real.log q)) ≤ q ^ (-ε) := by
    rw [big_gain_log ℓ κ j hp]
    exact Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg he)
  refine ⟨hb,(mul_le_mul_of_nonneg_left hb (inv_pos.mpr hp).le).trans_eq ?_⟩
  rw [← Real.rpow_neg_one,← Real.rpow_add hp,neg_add]

end Manin
