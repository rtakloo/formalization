import Manin.UnitaryChebotarev
import Manin.NilSplitting
import Mathlib.Order.Interval.Finset.SuccPred

/-! From the real-cutoff error bound for split rational primes to the
normalized integer count in §6. -/
namespace Manin
open Filter Topology
open scoped Classical

theorem split_normalization {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ) :
    Tendsto (fun x : ℝ => unitaryCount P x * Real.log x / x) atTop (𝓝 δ) := by
  obtain ⟨C, _, hC⟩ := h
  have ht : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  have he : unitaryCount P x * Real.log x / x - δ =
      (unitaryCount P x - δ * (x / Real.log x)) * (Real.log x / x) := by
    field_simp; ring
  rw [Real.dist_eq, he, abs_mul, abs_of_pos (div_pos hl hx0)]
  calc
    _ ≤ C * (x / (Real.log x)^2) * (Real.log x / x) :=
      mul_le_mul_of_nonneg_right hx (div_pos hl hx0).le
    _ = C / Real.log x := by field_simp; ring

theorem split_count_nat (P : Set ℕ) (n : ℕ) :
    unitaryCount P n = (((Finset.Ioc 0 n).filter (· ∈ P)).card : ℝ) := by
  have h : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_succ_left_eq_Ioc (0 : ℕ) n
  rw [unitaryCount, Nat.floor_natCast, h]

theorem nil_chebotarev_apply (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] : NilSplitCount E := by
  intro _
  have h := (split_normalization (unitary_split_estimate ht E)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, split_count_nat, unitarySplit, nilSplitPrimes] using h

end Manin
