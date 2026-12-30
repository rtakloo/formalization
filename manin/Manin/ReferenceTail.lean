import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! §3, Lemma 3.3. The product of the reference masses outside the first
n places is positive and tends to one. Work with logarithms so the limit
of the positive partial products is explicitly nonzero. -/

namespace Manin

open Filter Topology

noncomputable def referenceTail (a : ℕ → ℝ) (n : ℕ) : ℝ := ∏' k : ℕ, a (n + k)

variable {a : ℕ → ℝ}

theorem reference_log_summable (hs : Summable fun k => ‖a k - 1‖) :
    Summable fun k => Real.log (a k) := by
  simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs.of_norm

theorem reference_product_pos (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖) :
    0 < ∏' k, a k := by
  rw [← Real.rexp_tsum_eq_tprod hp (reference_log_summable hs)]
  exact Real.exp_pos _

theorem referenceTail_eq_exp (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖)
    (n : ℕ) : referenceTail a n = Real.exp (∑' k, Real.log (a (k+n))) := by
  have ht : Summable fun k => Real.log (a (k+n)) :=
    (summable_nat_add_iff n (f := fun k => Real.log (a k))).mpr (reference_log_summable hs)
  rw [Real.rexp_tsum_eq_tprod (fun k => hp (k+n)) ht]
  exact tprod_congr fun k => congrArg a (Nat.add_comm n k)

theorem referenceTail_pos (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖)
    (n : ℕ) : 0 < referenceTail a n := by
  rw [referenceTail_eq_exp hp hs]
  exact Real.exp_pos _

theorem reference_product_split (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖)
    (n : ℕ) : (∏' k, a k) = (∏ k ∈ Finset.range n, a k) * referenceTail a n := by
  have ht := reference_log_summable hs
  rw [referenceTail_eq_exp hp hs, ← Real.rexp_tsum_eq_tprod hp ht,
    ← ht.sum_add_tsum_nat_add n, Real.exp_add, Real.exp_sum]
  simp_rw [Real.exp_log (hp _)]

theorem tendsto_referenceTail (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖) :
    Tendsto (referenceTail a) atTop (𝓝 1) := by
  simpa only [← referenceTail_eq_exp hp hs, Real.exp_zero] using
    (tendsto_sum_nat_add (fun k => Real.log (a k))).rexp

theorem tendsto_referenceTail_complex (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖) :
    Tendsto (fun n => (referenceTail a n : ℂ)) atTop (𝓝 1) := by
  simpa only [Complex.ofReal_one] using Filter.tendsto_ofReal_iff.mpr (tendsto_referenceTail hp hs)

end Manin
