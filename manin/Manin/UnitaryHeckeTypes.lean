import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! Provisional A150. arXiv:2612.37749v1, §31, lines 7287–7339.
The finite type estimate uses a compact Weyl count. The orbital estimate takes
the squared norm bound for each double coset as input. Its application requires
the adjoint identity, the root index, GMO mixing, spectral truncation and the
Sobolev comparison on slices. -/

namespace Manin

open Finset Real
open scoped Classical

/-- The exponent of one plus the compact Laplacian for a single factor. -/
noncomputable def unitaryHeckeOrder (m : ℕ) (r : ℝ) : ℕ :=
  1 + ⌈r * (m + 1 : ℝ)⌉₊

private lemma hecke_type_bin {ι : Type} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    (m : ℕ) {r K : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (n : ℕ)
    (hc : ∀ i ∈ s, (2 : ℝ) ^ n ≤ c i)
    (hw : ∑ i ∈ s, (d i : ℝ) ^ 2 ≤ K * ((2 : ℝ) ^ n * 2) ^ ((m : ℝ) / 2)) :
    ∑ i ∈ s, (d i : ℝ) ^ (4 * r) * c i ^ (-2 * (unitaryHeckeOrder m r : ℝ)) ≤
      (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r) * (1 / 2 : ℝ) ^ n := by
  let L := (2 : ℝ) ^ n
  let M := K * (L * 2) ^ ((m : ℝ) / 2)
  let a := (unitaryHeckeOrder m r : ℝ)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hM : 0 ≤ M := by unfold M L; positivity
  have ha : r * (m + 1 : ℝ) + 1 ≤ a := by
    unfold a unitaryHeckeOrder
    push_cast
    linarith [Nat.le_ceil (r * (m + 1 : ℝ))]
  have hapos : 0 ≤ a := Nat.cast_nonneg _
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hexp : (m : ℝ) * r + -2 * a ≤ -1 := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hr)]
  calc
    _ ≤ ∑ i ∈ s, (d i : ℝ) ^ 2 * (M ^ (2 * r - 1) * L ^ (-2 * a)) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hd : (d i : ℝ) ^ 2 ≤ M :=
        (single_le_sum (f := fun j ↦ (d j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hi).trans hw
      have hpower : (d i : ℝ) ^ (4 * r) ≤ (d i : ℝ) ^ 2 * M ^ (2 * r - 1) := by
        rw [show 4 * r = (2 : ℕ) * (1 + (2 * r - 1) : ℝ) by push_cast; ring,
          rpow_natCast_mul (by positivity), rpow_add_of_nonneg (sq_nonneg _) zero_le_one
            (by linarith), rpow_one]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (sq_nonneg _) hd (by linarith))
          (sq_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul hpower
        (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hL) (hc i hi) (by linarith))
        (rpow_nonneg (zero_lt_one.trans_le (hL.trans (hc i hi))).le _) (by positivity)
    _ ≤ M * (M ^ (2 * r - 1) * L ^ (-2 * a)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by unfold L; positivity)
    _ = (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r) * L ^ ((m : ℝ) * r + -2 * a) := by
      rw [← mul_assoc, mul_comm M, ← rpow_add_one' hM (by linarith), sub_add_cancel]
      unfold M
      rw [mul_comm L (2 : ℝ), mul_rpow (by norm_num) (zero_le_one.trans hL), ← mul_assoc,
        mul_rpow (by positivity) (rpow_nonneg (zero_le_one.trans hL) _),
        ← rpow_mul (zero_le_one.trans hL), mul_assoc, ← rpow_add (zero_lt_one.trans_le hL),
        show (m : ℝ) / 2 * (2 * r) = m * r by ring]
    _ ≤ (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r) * L ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL hexp) (by positivity)
    _ = _ := by rw [rpow_neg_one, one_div, inv_pow]

/-- A uniform bound on all finite compact-type sums. The count is for the
compact regular representation, with multiplicity d i squared. -/
theorem unitary_hecke_type_sum {ι : Type} (d : ι → ℕ) (c : ι → ℝ) (m : ℕ)
    {r K : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (hc : ∀ i, 1 ≤ c i)
    (hw : ∀ (D : ℝ) (s : Finset ι), 1 ≤ D → (∀ i ∈ s, c i ≤ D) →
      ∑ i ∈ s, (d i : ℝ) ^ 2 ≤ K * D ^ ((m : ℝ) / 2)) (s : Finset ι) :
    ∑ i ∈ s, (d i : ℝ) ^ (4 * r) * c i ^ (-2 * (unitaryHeckeOrder m r : ℝ)) ≤
      2 * (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r) := by
  choose b hb using fun i ↦ exists_nat_pow_near (hc i) (by norm_num : (1 : ℝ) < 2)
  rw [← sum_fiberwise_of_maps_to (t := s.image b) (fun i hi ↦ mem_image_of_mem b hi)]
  calc
    _ ≤ ∑ n ∈ s.image b, (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r) * (1 / 2 : ℝ) ^ n := by
      refine sum_le_sum fun n _ ↦ hecke_type_bin _ d c m hr hK n ?_ ?_
      · intro i hi
        rw [← (mem_filter.mp hi).2]
        exact (hb i).1
      · refine hw _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by norm_num)) fun i hi ↦ ?_
        rw [← (mem_filter.mp hi).2, ← pow_succ]
        exact (hb i).2.le
    _ ≤ _ := by
      rw [← mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).sum_le_tsum (s.image b) (fun _ _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      norm_num at h
      exact h

/-- For one double coset, take the square root after splitting the squared
norm into the exceptional and complementary contributions. -/
theorem unitary_hecke_orbit_norm {q C S μ N : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (hμ : 0 ≤ μ) (hmass : μ ≤ q⁻¹)
    (hbound : N ^ 2 ≤ C * (μ + (1 - μ) * q ^ (-(1 : ℝ) / 8)) * S ^ 2) :
    N ≤ √(2 * C) * q ^ (-(1 : ℝ) / 16) * S := by
  have hq0 := zero_lt_one.trans_le hq
  have hrate : q⁻¹ ≤ q ^ (-(1 : ℝ) / 8) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hsum : μ + (1 - μ) * q ^ (-(1 : ℝ) / 8) ≤ 2 * q ^ (-(1 : ℝ) / 8) := by
    have h := mul_le_mul_of_nonneg_right (sub_le_self 1 hμ)
      (rpow_nonneg hq0.le (-(1 : ℝ) / 8))
    linarith [hmass.trans hrate]
  have hsquare : N ^ 2 ≤ (√(2 * C) * q ^ (-(1 : ℝ) / 16) * S) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← rpow_mul_natCast hq0.le,
      show -(1 : ℝ) / 16 * (2 : ℕ) = -(1 : ℝ) / 8 by norm_num, mul_comm 2 C, mul_assoc C]
    exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC)
      (sq_nonneg _))
  nlinarith [show 0 ≤ √(2 * C) * q ^ (-(1 : ℝ) / 16) * S by positivity]

/-- Convex averaging uses the individual norm estimates, with weights
allowed to depend on the prime. -/
theorem unitary_hecke_mixture_norm {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w μ : ι → ℝ) (v : ι → E) {q C S : ℝ}
    (hq : 1 ≤ q) (hC : 0 ≤ C) (hS : 0 ≤ S) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (hμ : ∀ i ∈ s, 0 ≤ μ i) (hmass : ∀ i ∈ s, μ i ≤ q⁻¹)
    (hbound : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ C * (μ i + (1 - μ i) * q ^ (-(1 : ℝ) / 8)) * S ^ 2) :
    ‖∑ i ∈ s, w i • v i‖ ≤ √(2 * C) * q ^ (-(1 : ℝ) / 16) * S := by
  calc
    _ ≤ ∑ i ∈ s, w i * (√(2 * C) * q ^ (-(1 : ℝ) / 16) * S) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left
        (unitary_hecke_orbit_norm hq hC hS (hμ i hi) (hmass i hi) (hbound i hi)) (hw i hi)
    _ = _ := by rw [← sum_mul, hs, one_mul]

end Manin
