import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3, Lemma 3.3, Step 2. Quantitative cancellation of the local
first-order terms. Multiplication need not commute. -/

namespace Manin

variable {E : Type*} [NormedRing E]

/-- The ordered regularizing product with largest index on the left. -/
noncomputable def localTheta (T : ℕ → E) : ℕ → E
  | 0 => 1
  | m + 1 => (1 - T m) * localTheta T m

variable {T L : ℕ → E} {r δ : ℝ} {e : E}

/-- The higher-degree terms can be included with L i = 0. The argument
uses no bound on the norm of the identity. -/
theorem norm_local_cancel (m : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hT : ∀ i < m, ‖T i‖ ≤ r) (hL : ∀ i < m, ‖L i‖ ≤ r)
    (hTL : ∀ i < m, ‖T i - L i‖ ≤ r ^ 2) (he : ‖e‖ ≤ δ) :
    ‖(1 + (∑ i ∈ Finset.range m, L i) + e) * localTheta T m - 1‖ ≤
      2 ^ m * (δ + m * r ^ 2) := by
  induction m generalizing δ e with
  | zero => simpa [localTheta] using he
  | succ m ih =>
    let s := ∑ i ∈ Finset.range (m+1), L i
    let e' := e + (L m - T m) - (s + e) * T m
    have hs : ‖s‖ ≤ ((m : ℝ) + 1) * r := by
      have h := norm_sum_le_of_le (Finset.range (m+1))
        (fun i hi => hL i (Finset.mem_range.mp hi))
      simpa [s] using h
    have he' : ‖e'‖ ≤ 2 * δ + ((m : ℝ) + 2) * r ^ 2 := by
      have hd := hTL m m.lt_succ_self
      rw [norm_sub_rev] at hd
      have hmul : ‖(s + e) * T m‖ ≤ (((m : ℝ) + 1) * r + δ) * r :=
        (norm_mul_le _ _).trans
          (mul_le_mul ((norm_add_le _ _).trans (add_le_add hs he))
            (hT m m.lt_succ_self) (norm_nonneg _)
            (add_nonneg (mul_nonneg (by positivity) hr) ((norm_nonneg _).trans he)))
      refine (norm_sub_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add he hd)) hmul).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left hr1 ((norm_nonneg _).trans he)]
    have hstep : (1 + s + e) * (1 - T m) =
        1 + (∑ i ∈ Finset.range m, L i) + e' := by
      change (1 + s + e) * (1 - T m) = 1 + _ + (e + (L m - T m) - (s + e) * T m)
      rw [mul_sub, mul_one, add_mul, add_mul, one_mul, add_mul]
      dsimp only [s]
      rw [Finset.sum_range_succ]
      abel
    rw [localTheta, ← mul_assoc, hstep]
    refine (ih (fun i hi => hT i (Nat.lt_succ_of_lt hi))
      (fun i hi => hL i (Nat.lt_succ_of_lt hi))
      (fun i hi => hTL i (Nat.lt_succ_of_lt hi)) he').trans_eq ?_
    rw [pow_succ, Nat.cast_succ]
    ring

/-- A uniform bound when the number of factors varies with the place. -/
theorem norm_local_cancel_uniform {m N : ℕ} (hm : m ≤ N) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hT : ∀ i < m, ‖T i‖ ≤ r) (hL : ∀ i < m, ‖L i‖ ≤ r)
    (hTL : ∀ i < m, ‖T i - L i‖ ≤ r ^ 2) (he : ‖e‖ ≤ δ) :
    ‖(1 + (∑ i ∈ Finset.range m, L i) + e) * localTheta T m - 1‖ ≤
      (2 ^ N * ((N : ℝ) + 1)) * (δ + r ^ 2) := by
  refine (norm_local_cancel m hr hr1 hT hL hTL he).trans ?_
  rw [mul_assoc]
  have hδ := (norm_nonneg _).trans he
  have hN := Nat.cast_nonneg (α := ℝ) N
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) ?_
    (add_nonneg hδ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (by positivity)
  have hmr : (m : ℝ) ≤ N := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_right hmr (sq_nonneg r), mul_nonneg hN hδ, sq_nonneg r]

end Manin
