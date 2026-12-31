import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! §6. Summable nonnegative local weights at most one half give a
summable Euler expansion over all finitely supported exponents. -/

namespace Manin

theorem geometric_subset_le_exp {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2)
    (s : Finset ℕ) : ∑ k ∈ s, r ^ k ≤ Real.exp (2 * r) := by
  have hr : r < 1 := by linarith
  have hs := hasSum_geometric_of_lt_one h0 hr
  calc
    _ ≤ ∑' k : ℕ, r ^ k := hs.summable.sum_le_tsum s (fun k _ => pow_nonneg h0 k)
    _ = (1 - r)⁻¹ := hs.tsum_eq
    _ ≤ 2 * r + 1 := by
      rw [← one_div, div_le_iff₀ (sub_pos.mpr hr)]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    _ ≤ _ := Real.add_one_le_exp _

theorem summable_exponent_products {ι : Type*} {a : ι → ℝ}
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1/2) (hs : Summable a) :
    Summable (fun n : ι →₀ ℕ => n.prod (fun i k => a i ^ k)) := by
  classical
  refine summable_of_sum_le (c := Real.exp (2 * ∑' i, a i))
    (fun n => Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) (n i)) fun s => ?_
  let t := s.biUnion Finsupp.support
  let b (i : ι) := s.image (fun n => n i)
  let e (n : ι →₀ ℕ) : ∀ i ∈ t, ℕ := fun i _ => n i
  have ht (n) (hn : n ∈ s) : n.support ⊆ t :=
    fun i hi => Finset.mem_biUnion.mpr ⟨n, hn, hi⟩
  have hi : Set.InjOn e s := by
    intro n hn m hm h
    ext i
    by_cases hmem : i ∈ t
    · exact congrFun (congrFun h i) hmem
    · exact (Finsupp.not_mem_support_iff.mp (fun h => hmem (ht n hn h))).trans
        (Finsupp.not_mem_support_iff.mp (fun h => hmem (ht m hm h))).symm
  have hsub : s.image e ⊆ t.pi b := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_pi.mpr fun i _ => Finset.mem_image.mpr ⟨n, hn, rfl⟩
  calc
    _ = ∑ p ∈ s.image e, ∏ i ∈ t.attach, a i.val ^ (p i.val i.property) := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [n.prod_of_support_subset (ht n hn) _ (fun _ _ => pow_zero _)]
      exact (Finset.prod_attach t (fun i => a i ^ n i)).symm
    _ ≤ ∑ p ∈ t.pi b, ∏ i ∈ t.attach, a i.val ^ (p i.val i.property) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.prod_nonneg fun i _ => pow_nonneg (h0 i.val) _
    _ = ∏ i ∈ t, ∑ k ∈ b i, a i ^ k :=
      (Finset.prod_sum (κ := fun _ => ℕ) t b (fun i k => a i ^ k)).symm
    _ ≤ ∏ i ∈ t, Real.exp (2 * a i) := Finset.prod_le_prod
      (fun i _ => Finset.sum_nonneg fun _ _ => pow_nonneg (h0 i) _)
      (fun i _ => geometric_subset_le_exp (h0 i) (h1 i) _)
    _ = Real.exp (2 * ∑ i ∈ t, a i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum t (fun i _ => h0 i)) zero_le_two)

end Manin
