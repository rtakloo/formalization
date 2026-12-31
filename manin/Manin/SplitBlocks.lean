import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §6, Corollary 6.4. The analytic step from a positive asymptotic
for counts at powers of two to divergence of the reciprocal series.
The counting estimate itself is an input. -/

namespace Manin

open Filter Topology

variable {Q : Set ℕ} [DecidablePred (· ∈ Q)]

/-- Disjoint intervals give summable block sums whenever the reciprocal
series is summable. A lower bound of order 2^k/k contradicts this. -/
theorem split_reciprocals_of_blocks {c : ℝ} (hc : 0 < c)
    (hb : ∀ᶠ k : ℕ in atTop, c * (2 : ℝ)^k / k ≤
      (((Finset.Ioc (2^k) (2^(k+1))).filter (· ∈ Q)).card : ℝ)) :
    ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹) := by
  intro hs
  let a := Q.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  let B := fun k : ℕ => (Finset.Ioc (2^k) (2^(k+1))).filter (· ∈ Q)
  have ha : Summable a :=
    (summable_subtype_iff_indicator (s := Q) (f := fun n : ℕ => (n : ℝ)⁻¹)).mp hs
  have hnn (n : ℕ) : 0 ≤ a n := by
    unfold a
    by_cases hn : n ∈ Q
    · rw [Set.indicator_of_mem hn]
      exact inv_nonneg.mpr (Nat.cast_nonneg n)
    · exact (Set.indicator_of_not_mem hn (fun n : ℕ => (n : ℝ)⁻¹)).symm.le
  have hdis (k j : ℕ) (hk : k < j) : Disjoint (B k) (B j) := by
    have hp : 2^(k+1) ≤ (2 : ℕ)^j := pow_le_pow_right₀ (by decide) hk
    exact (Finset.Ioc_disjoint_Ioc_of_le hp).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum : Summable (fun k => ∑ n ∈ B k, a n) := by
    refine summable_of_sum_le (c := ∑' n, a n)
      (fun k => Finset.sum_nonneg fun n _ => hnn n) ?_
    intro s
    have hd : Set.PairwiseDisjoint (↑s) B := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdis i j h
      · exact (hdis j i h).symm
    rw [← Finset.sum_biUnion hd]
    exact ha.sum_le_tsum _ fun n _ => hnn n
  apply Real.not_summable_natCast_inv
  refine Summable.of_norm_bounded_eventually_nat _ (hsum.mul_left (c / 2)⁻¹) ?_
  filter_upwards [hb] with k hk
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
  apply (le_inv_mul_iff₀ (half_pos hc)).mpr
  calc
    _ = c * (2 : ℝ)^k / k * ((2 : ℝ)^(k+1))⁻¹ := by
      rw [pow_succ, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hp : (2 : ℝ)^k ≠ 0 := by positivity
      calc
        _ = c * 2⁻¹ * (k : ℝ)⁻¹ * (2^k * ((2 : ℝ)^k)⁻¹) := by rw [mul_inv_cancel₀ hp, mul_one]
        _ = _ := by ring
    _ ≤ ((B k).card : ℝ) * ((2 : ℝ)^(k+1))⁻¹ :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = ∑ _n ∈ B k, ((2 : ℝ)^(k+1))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B k, a n := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hI,hQ⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hI
      rw [show a n = (n : ℝ)⁻¹ from Set.indicator_of_mem hQ _]
      exact inv_anti₀ (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl)) (by exact_mod_cast hr)

/-- Subtract the normalized cumulative counts at consecutive powers
of two. The shift changes the normalization by a factor tending to two. -/
theorem tendsto_dyadic_block_counts {δ : ℝ}
    (h : Tendsto (fun k : ℕ =>
      (((Finset.Ioc 0 (2^k)).filter (· ∈ Q)).card : ℝ) * k / (2 : ℝ)^k) atTop (𝓝 δ)) :
    Tendsto (fun k : ℕ =>
      (((Finset.Ioc (2^k) (2^(k+1))).filter (· ∈ Q)).card : ℝ) * k / (2 : ℝ)^k)
      atTop (𝓝 δ) := by
  have ht := (((h.comp (tendsto_add_atTop_nat 1)).mul_const 2).mul
    (tendsto_natCast_div_add_atTop (1 : ℝ))).sub h
  rw [show δ * 2 * 1 - δ = δ by ring] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have hpow : (2 : ℕ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  have hd : Disjoint ((Finset.Ioc 0 (2^k)).filter (· ∈ Q))
      ((Finset.Ioc (2^k) (2^(k+1))).filter (· ∈ Q)) :=
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [Function.comp_apply, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hpow,
    Finset.filter_union, Finset.card_union_of_disjoint hd, Nat.cast_add, Nat.cast_one,
    pow_succ (2 : ℝ)]
  field_simp
  ring

/-- A positive dyadic count asymptotic is sufficient even if the set
contains finitely many exceptional indices. -/
theorem split_reciprocals_of_dyadic_counts {δ : ℝ} (hδ : 0 < δ)
    (h : Tendsto (fun k : ℕ =>
      (((Finset.Ioc 0 (2^k)).filter (· ∈ Q)).card : ℝ) * k / (2 : ℝ)^k) atTop (𝓝 δ)) :
    ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹) := by
  refine split_reciprocals_of_blocks (half_pos hδ) ?_
  filter_upwards [(tendsto_dyadic_block_counts h).eventually
    (lt_mem_nhds (half_lt_self hδ)), eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk₀ : (0 : ℝ) < k)).mpr
    ((le_div_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mp hk.le)

end Manin
