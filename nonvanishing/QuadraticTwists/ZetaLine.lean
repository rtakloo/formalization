import QuadraticTwists.ConductorPrimes
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The zeta factor on the line of integration (§20.3)

§20.3 uses |ζ(1+z/U)| ≪ U on Re z = 1. We prove, for every δ > 0 and
real τ, ‖ζ(1+δ+iτ)‖ ≤ 1 + 1/(δ log 2), by grouping n in dyadic blocks
and summing a geometric series. With δ = 1/U this gives
|ζ(1+(1+iτ)/U)| ≤ 1 + U/log 2.
-/

noncomputable section
open Real Finset Complex

namespace QuadraticTwists.Exceptions.Ratio

/-- Finite partial sums of ∑ (n+1)^{-1-δ}. -/
theorem zeta_partial {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ range N, ((n:ℝ)+1)^(-(1+δ)) ≤ 1 + 1/(δ * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set lam := δ * Real.log 2
  have hlam : 0 < lam := by positivity
  set g : ℕ → ℕ := fun n => Nat.log 2 (n+1)
  set M := (range N).sup g + 1
  have hmap : ∀ n ∈ range N, g n ∈ range M := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := g) hn))
  rw [← sum_fiberwise_of_maps_to hmap]
  have hfib (k : ℕ) : ∑ n ∈ (range N).filter (fun n => g n = k), ((n:ℝ)+1)^(-(1+δ)) ≤
      Real.exp (-lam) ^ k := by
    have h2k : (0:ℝ) < 2^k := by positivity
    have hsub : (range N).filter (fun n => g n = k) ⊆ Finset.Ico (2^k - 1) (2^(k+1) - 1) := by
      intro n hn
      simp only [mem_filter, g] at hn
      have h1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n+1)
      rw [hn.2] at h1 h2
      simp only [Finset.mem_Ico]; omega
    have hterm : ∀ n ∈ (range N).filter (fun n => g n = k),
        ((n:ℝ)+1)^(-(1+δ)) ≤ ((2:ℝ)^k)^(-(1+δ)) := by
      intro n hn
      simp only [mem_filter, g] at hn
      have h1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      rw [hn.2] at h1
      exact Real.rpow_le_rpow_of_nonpos h2k (by exact_mod_cast h1) (by linarith)
    have hcard : (((range N).filter (fun n => g n = k)).card : ℝ) ≤ 2^k := by
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      have h : 2^(k+1) - 1 - (2^k - 1) = 2^k := by
        have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
      rw [h] at this; exact_mod_cast this
    calc ∑ n ∈ (range N).filter (fun n => g n = k), ((n:ℝ)+1)^(-(1+δ))
        ≤ ∑ n ∈ (range N).filter (fun n => g n = k), ((2:ℝ)^k)^(-(1+δ)) := sum_le_sum hterm
      _ = (((range N).filter (fun n => g n = k)).card : ℝ) * ((2:ℝ)^k)^(-(1+δ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^k * ((2:ℝ)^k)^(-(1+δ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg h2k.le _)
      _ = Real.exp (-lam) ^ k := by
          rw [Real.rpow_def_of_pos h2k, Real.log_pow, ← Real.exp_nat_mul]
          rw [show (2:ℝ)^k = Real.exp (k * Real.log 2) by
            rw [← Real.log_pow, Real.exp_log (by positivity)]]
          rw [← Real.exp_add]; congr 1; simp only [lam]; ring
  set r := Real.exp (-lam)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc ∑ k ∈ range M, ∑ n ∈ (range N).filter (fun n => g n = k), ((n:ℝ)+1)^(-(1+δ))
      ≤ ∑ k ∈ range M, r^k := sum_le_sum fun k _ => hfib k
    _ ≤ 1/(1-r) := by
        have hg := geom_sum_mul r M
        rw [le_div_iff₀ (by linarith)]
        have : (∑ k ∈ range M, r^k) * (1 - r) = 1 - r^M := by linarith
        rw [this]; linarith [pow_pos hr0 M]
    _ ≤ 1 + 1/lam := by
        -- 1/(1-r) ≤ 1 + 1/lam ⟸ r ≤ 1/(1+lam) ⟸ 1 + lam ≤ e^lam
        have he := Real.add_one_le_exp lam
        have hre : r * Real.exp lam = 1 := by simp only [r]; rw [← Real.exp_add]; simp
        rw [div_le_iff₀ (by linarith)]
        have : r * (1 + lam) ≤ 1 := by nlinarith
        have h1 : (1 + 1/lam) * (1 - r) = 1 - r + (1 - r)/lam := by ring
        rw [h1]
        have h2 : r ≤ (1 - r)/lam := by
          rw [le_div_iff₀ hlam]; linarith
        linarith

/-- ‖ζ(1+δ+iτ)‖ ≤ 1 + 1/(δ log 2) for δ > 0. -/
theorem zeta_line {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    ‖riemannZeta (((1+δ:ℝ):ℂ) + τ*I)‖ ≤ 1 + 1/(δ * Real.log 2) := by
  set s : ℂ := ((1+δ:ℝ):ℂ) + τ*I
  have hs : 1 < s.re := by simp [s]; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hn (n : ℕ) : ‖1 / ((n:ℂ)+1)^s‖ = ((n:ℝ)+1)^(-(1+δ)) := by
    rw [norm_div, norm_one, show ((n:ℂ)+1) = ((n+1 : ℕ) : ℂ) by push_cast; ring,
      norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div, ← Real.rpow_neg (by positivity)]
    simp [s]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ 1 + 1/(δ * Real.log 2) := by positivity
  have hfin (t : Finset ℕ) : ∑ n ∈ t, ‖1 / ((n:ℂ)+1)^s‖ ≤ 1 + 1/(δ * Real.log 2) := by
    simp only [hn]
    refine (sum_le_sum_of_subset_of_nonneg (t := range (t.sup id + 1)) ?_
      (fun n _ _ => by positivity)).trans (zeta_partial hδ _)
    intro n hn; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  have hsum : Summable fun n : ℕ => ‖1 / ((n:ℂ)+1)^s‖ :=
    summable_of_sum_le (fun n => norm_nonneg _) hfin
  exact (norm_tsum_le_tsum_norm hsum).trans (tsum_le_of_sum_le' hB hfin)

/-- On Re z = 1 with U ≥ 1: ‖ζ(1+z/U)‖ ≤ 1 + U/log 2 ≤ 3U. -/
theorem zeta_shift {U : ℝ} (hU : 1 ≤ U) {z : ℂ} (hz : z.re = 1) :
    ‖riemannZeta (1 + z/((U:ℝ):ℂ))‖ ≤ 3 * U := by
  have hU0 : 0 < U := by linarith
  rw [shift_point hU0 hz]
  refine (zeta_line (δ := 1/U) (by positivity) _).trans ?_
  have hl2 : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this ⊢; linarith
  have : 1/(1/U * Real.log 2) = U / Real.log 2 := by field_simp
  rw [this]
  have h3 : U / Real.log 2 ≤ 2 * U := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

end QuadraticTwists.Exceptions.Ratio
