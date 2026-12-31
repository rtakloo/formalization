import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §19. A logarithmically weighted sum of unconditional divisibility
probabilities. The required rational Chebyshev bound follows from the
elementary estimate for the primorial. -/

namespace Manin
open Real Finset

theorem unitary_chebyshev (n : ℕ) :
    (∑ p ∈ (range (n+1)).filter Nat.Prime, log p) ≤ (n : ℝ) * log 4 := by
  have hp : ∀ p ∈ (range (n+1)).filter Nat.Prime, (p : ℝ) ≠ 0 :=
    fun p h => Nat.cast_ne_zero.mpr (mem_filter.mp h).2.ne_zero
  rw [← log_prod _ _ hp, ← Nat.cast_prod, ← Real.log_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr (primorial_pos n))
    (by exact_mod_cast primorial_le_4_pow n)

/-- Summation by parts with the endpoint term retained. -/
private theorem prime_log_partial (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ (range (n+1)).filter Nat.Prime, log p / p) ≤
      (∑ p ∈ (range (n+1)).filter Nat.Prime, log p) / n +
        log 4 * ((harmonic n : ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_filter, sum_range_succ, harmonic_succ]
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let θ := ∑ p ∈ (range (n+1)).filter Nat.Prime, log p
    have hb : θ / n ≤ θ / ((n : ℝ) + 1) + log 4 * ((n : ℝ) + 1)⁻¹ := by
      have h : θ ≤ (n : ℝ) * log 4 := unitary_chebyshev n
      field_simp
      rw [div_le_div_iff₀ hn' (by positivity)]
      linarith
    unfold θ at hb
    simp only [sum_filter] at hb ih ⊢
    rw [sum_range_succ, sum_range_succ (n := n+1), harmonic_succ]
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, add_div]
    split_ifs
    · linarith
    · rw [zero_div]
      linarith

theorem unitary_log_reciprocal (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ (range (n+1)).filter Nat.Prime, log p / p) ≤ log 4 * (1 + log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := (div_le_iff₀ hn').mpr
    ((unitary_chebyshev n).trans_eq (mul_comm _ _))
  have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
    (show 0 ≤ log 4 by exact log_nonneg (by norm_num))
  linarith [prime_log_partial n hn]

theorem unitary_log_bound (w : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ p : ℕ, p.Prime → w p ≤ C / p) {B ν : ℝ} (hb : 1 ≤ B) (hn : 0 ≤ ν) :
    (∑ p ∈ (range (⌊B ^ ν⌋₊ + 1)).filter Nat.Prime, log p * w p) ≤
      C * log 4 * (1 + ν * log B) := by
  have hB := zero_lt_one.trans_le hb
  have hN : 1 ≤ ⌊B ^ ν⌋₊ := (Nat.one_le_floor_iff _).mpr (one_le_rpow hb hn)
  have hN' : (0 : ℝ) < ⌊B ^ ν⌋₊ := by exact_mod_cast hN
  have hlog := log_le_log hN' (Nat.floor_le (rpow_nonneg hB.le ν))
  rw [log_rpow hB] at hlog
  calc
    _ ≤ C * ∑ p ∈ (range (⌊B ^ ν⌋₊ + 1)).filter Nat.Prime, log p / p := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := (mem_filter.mp hp).2
      have hl := log_nonneg (by exact_mod_cast h.one_le : (1 : ℝ) ≤ p)
      refine (mul_le_mul_of_nonneg_left (hw p h) hl).trans_eq ?_
      ring
    _ ≤ C * (log 4 * (1 + ν * log B)) :=
      mul_le_mul_of_nonneg_left ((unitary_log_reciprocal _ hN).trans
        (mul_le_mul_of_nonneg_left (by linarith) (log_nonneg (by norm_num)))) hc
    _ = _ := (mul_assoc _ _ _).symm

end Manin
