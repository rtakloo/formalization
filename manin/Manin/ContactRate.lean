import Manin.BranchEstimate
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Lemma 6.2. Relative first-contact mass on a split component.
N is the number of smooth reduction points and ω is the total local mass. -/

namespace Manin
open Asymptotics Filter

variable {q C D N ω : ℝ} {d : ℕ}

/-- Once q ≥ 2C the denominator is at least one half. -/
theorem contact_inverse_mass_bound (hq : 0 < q) (hC : 0 ≤ C) (hc : 2 * C ≤ q)
    (hω : |ω - 1| ≤ C * q⁻¹) :
    1 / 2 ≤ ω ∧ |ω⁻¹ - 1| ≤ 2 * C * q⁻¹ := by
  have hc' : C * q⁻¹ ≤ 1 / 2 := (mul_inv_le_iff₀ hq).mpr (by linarith)
  have hw : 1 / 2 ≤ ω := by linarith [(abs_le.mp (hω.trans hc')).1]
  have hp : 0 < ω := by linarith
  refine ⟨hw, ?_⟩
  rw [abs_sub_comm, ← one_div, one_sub_div hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ C * q⁻¹ := hω
    _ ≤ C * q⁻¹ * (2 * ω) :=
      le_mul_of_one_le_right (mul_nonneg hC (inv_nonneg.mpr hq.le)) (by linarith)
    _ = _ := by ring

/-- Insert the first-order lift proportion and the reciprocal total mass
in the branch estimate of Lemma 3.2. The constant is uniform in d. -/
theorem split_contact_error (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 2 * C ≤ q) (hω : |ω - 1| ≤ C * q⁻¹)
    (hN : |N - q ^ (d - 1)| ≤ D * q ^ (d - 1) * Real.sqrt q⁻¹) :
    |N * (q - 1) / (q ^ (d + 1) * ω) - q⁻¹| ≤
      (2 * C + 1) * (D + 1) * q ^ (-(1 + (1 / 2 : ℝ))) := by
  have hp : 0 < q := by linarith
  have hL : ‖((ω⁻¹ : ℝ) : ℂ) - 1‖ ≤ 2 * C * q⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (contact_inverse_mass_bound hp hC hc hω).2
  have hB : ‖(N : ℂ) - 1 * (q : ℂ) ^ (d - 1)‖ ≤ D * q ^ (d - 1) * Real.sqrt q⁻¹ := by
    rwa [one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hr := norm_raw_branch_coefficient hq hd (mul_nonneg (by norm_num) hC) hD
    hL (norm_one (α := ℂ)).le hB
  have he : N * (q - 1) / (q ^ (d + 1) * ω) =
      ω⁻¹ * (1 - q⁻¹) * N / q ^ d := by
    rw [pow_succ, ← one_div q, one_sub_div hp.ne']
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]
  rwa [one_div, ← Complex.ofReal_inv] at hr

/-- The error is at most half the main term once √q ≥ 2B. -/
theorem split_contact_lower {B r : ℝ} (hq : 0 < q) (hB : (2 * B) ^ 2 ≤ q)
    (he : |r - q⁻¹| ≤ B * q ^ (-(1 + (1 / 2 : ℝ)))) :
    1 / (2 * q) ≤ r := by
  have hs : B * Real.sqrt q⁻¹ ≤ 1 / 2 := by
    rw [Real.sqrt_inv, mul_inv_le_iff₀ (Real.sqrt_pos.mpr hq)]
    linarith [Real.le_sqrt_of_sq_le hB]
  have hb := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hq.le)
  rw [← inv_mul_sqrt_inv_eq_rpow hq, mul_left_comm] at he
  rw [one_div, mul_inv]
  linarith [(abs_le.mp (he.trans hb)).1]

/-- The uniform asymptotic and the eventual lower bound are simultaneous,
without imposing positivity on any exceptional initial mass. -/
theorem split_contact_rate {ι : Type*} {l : Filter ι} {q N ω : ι → ℝ}
    (hd : 1 ≤ d) (hq : Tendsto q l atTop)
    (hω : (fun i => ω i - 1) =O[l] (fun i => (q i)⁻¹))
    (hN : (fun i => N i - q i ^ (d - 1)) =O[l]
      (fun i => q i ^ (d - 1) * Real.sqrt (q i)⁻¹)) :
    ((fun i => N i * (q i - 1) / (q i ^ (d + 1) * ω i) - (q i)⁻¹) =O[l]
      (fun i => q i ^ (-(1 + (1 / 2 : ℝ))))) ∧
    ∀ᶠ i in l, 1 / (2 * q i) ≤ N i * (q i - 1) / (q i ^ (d + 1) * ω i) := by
  obtain ⟨C,hC,hc⟩ := hω.exists_nonneg
  obtain ⟨D,hD,hd'⟩ := hN.exists_nonneg
  let B := (2 * C + 1) * (D + 1)
  have ht : ∀ᶠ i in l, 0 < q i ∧
      |N i * (q i - 1) / (q i ^ (d + 1) * ω i) - (q i)⁻¹| ≤
        B * q i ^ (-(1 + (1 / 2 : ℝ))) := by
    filter_upwards [hc.bound, hd'.bound, hq.eventually_ge_atTop 2,
      hq.eventually_ge_atTop (2 * C)] with i hw hn hq' hc'
    have hp : 0 < q i := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hw
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le _)
      (Real.sqrt_nonneg _)), ← mul_assoc] at hn
    exact ⟨hp, split_contact_error hq' hd hC hD hc' hw hn⟩
  constructor
  · refine IsBigO.of_bound B ?_
    filter_upwards [ht] with i hi
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _)]
    exact hi.2
  · filter_upwards [ht, hq.eventually_ge_atTop ((2 * B) ^ 2)] with i hi hB
    exact split_contact_lower hi.1 hB hi.2

end Manin
