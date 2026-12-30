import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# Passing from truncated limits to the full limit

The final tail argument in arXiv:2612.37749v1, §4, pp. 31–32.
Positive integer cutoffs suffice. The truncated limit and the exponential
tail bound are separate inputs. Only the constant C must be uniform in n,
and the threshold for B may depend on the chosen cutoff.
-/

open Filter
open scoped Topology

namespace Manin

/-- Recover the limiting integral from the strips −n ≤ z ≤ 0. -/
theorem tendsto_of_exp_tail {F : ℝ → ℂ} {G : ℕ → ℝ → ℂ} {L : ℂ} {C : ℝ}
    (hG : ∀ n : ℕ, 0 < n → Tendsto (G n) atTop (𝓝 ((1 - (Real.exp (-(n : ℝ)) : ℂ)) * L)))
    (hError : ∀ n : ℕ, 0 < n → ∀ᶠ B in atTop, ‖F B - G n B‖ ≤ C * Real.exp (-(n : ℝ))) :
    Tendsto F atTop (𝓝 L) := by
  let T (n : ℕ) := (1 - (Real.exp (-(n : ℝ)) : ℂ)) * L
  have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop (𝓝 L) := by
    simpa [T] using ((he.ofReal.const_sub (1 : ℂ)).mul_const L)
  have hbound : Tendsto (fun n : ℕ => C * Real.exp (-(n : ℝ)) + dist (T n) L)
      atTop (𝓝 0) := by
    simpa using (he.const_mul C).add (hT.dist (tendsto_const_nhds (x := L)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hbound.eventually (gt_mem_nhds hε))).exists
  have hstrip : Tendsto (fun B => C * Real.exp (-(n : ℝ)) + dist (G n B) L)
      atTop (𝓝 (C * Real.exp (-(n : ℝ)) + dist (T n) L)) :=
    ((hG n hn).dist tendsto_const_nhds).const_add _
  filter_upwards [hError n hn, hstrip.eventually (gt_mem_nhds hsmall)] with B hB hdist
  rw [← dist_eq_norm] at hB
  exact (dist_triangle (F B) (G n B) L).trans_lt ((add_le_add hB le_rfl).trans_lt hdist)

end Manin
