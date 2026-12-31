import Manin.SplitBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The density input needed for split rational primes is for a single
fixed extension. No rate of convergence is needed here. -/
namespace Manin
open Filter Topology

variable {δ : ℝ}

theorem dyadic_density_rescale (k : ℕ) (x : ℝ) :
    x * Real.log ((↑((2 : ℕ)^k)) : ℝ) / (↑((2 : ℕ)^k) : ℝ) / Real.log 2 =
      x * k / (2 : ℝ)^k := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc, div_right_comm,
    mul_div_cancel_right₀ _ hl.ne']

theorem tendsto_dyadic_density (f : ℕ → ℝ)
    (hd : Tendsto (fun x : ℕ => f x * Real.log x / x) atTop (𝓝 δ)) :
    Tendsto (fun k : ℕ => f (2^k) * k / (2 : ℝ)^k) atTop (𝓝 (δ / Real.log 2)) := by
  have hp : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  exact ((hd.comp hp).div_const (Real.log 2)).congr'
    (Eventually.of_forall fun k => dyadic_density_rescale k (f (2^k)))

theorem split_reciprocals_of_density {Q : Set ℕ} [DecidablePred (· ∈ Q)] (hδ : 0 < δ)
    (hd : Tendsto (fun x : ℕ => (((Finset.Ioc 0 x).filter (· ∈ Q)).card : ℝ) *
      Real.log x / x) atTop (𝓝 δ)) :
    ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact split_reciprocals_of_dyadic_counts (Q := Q) (div_pos hδ hl)
    (tendsto_dyadic_density (fun x => ((Finset.Ioc 0 x).filter (· ∈ Q)).card) hd)

end Manin
