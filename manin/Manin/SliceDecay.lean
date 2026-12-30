import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

/-! §6.1, Step 3. The product of the mean squared contraction factors
tends to zero, even after any fixed finite set of places is excluded. -/

namespace Manin

open Filter Topology

variable {ι : Type*} {p : ι → ℝ} {ρ : ℝ}

theorem tendsto_sum_sdiff_of_not_summable [DecidableEq ι] (hp : ∀ v, 0 ≤ p v)
    (hdiv : ¬ Summable p) (bad : Finset ι) :
    Tendsto (fun s : Finset ι => ∑ v ∈ s \ bad, p v) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  have hex : ∃ s : Finset ι, c + (∑ v ∈ bad, p v) < ∑ v ∈ s, p v := by
    by_contra! h
    exact hdiv (summable_of_sum_le hp h)
  obtain ⟨s,hs⟩ := hex
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop bad] with t hst hbt
  have h := hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hst (fun v _ _ => hp v))
  rw [← Finset.sum_sdiff hbt] at h
  exact (lt_of_add_lt_add_right h).le

theorem tendsto_slice_product_sdiff [DecidableEq ι] (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1) (hdiv : ¬ Summable p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (bad : Finset ι) :
    Tendsto (fun s : Finset ι => ∏ v ∈ s \ bad, (1 - (1 - ρ ^ 2) * p v)) atTop (𝓝 0) := by
  have hc : 0 < 1 - ρ ^ 2 := sub_pos.mpr (by
    rw [sq]
    exact (mul_le_of_le_one_right hρ hρ1.le).trans_lt hρ1)
  have hn (v : ι) : 0 ≤ 1 - (1 - ρ ^ 2) * p v := sub_nonneg.mpr
    ((mul_le_of_le_one_right hc.le (hp1 v)).trans (sub_le_self _ (sq_nonneg _)))
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sum_sdiff_of_not_summable hp hdiv bad).const_mul_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun s => Finset.prod_nonneg fun v _ => hn v) ?_
  intro s
  simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod (fun v _ => hn v) (fun v _ => Real.one_sub_le_exp_neg _)

theorem tendsto_slice_product (hp : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hdiv : ¬ Summable p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun s : Finset ι => ∏ v ∈ s, (1 - (1 - ρ ^ 2) * p v)) atTop (𝓝 0) := by
  classical
  simpa using tendsto_slice_product_sdiff hp hp1 hdiv hρ hρ1 ∅

/-- Choose a finite set made up entirely of allowed places. -/
theorem exists_slice_product_lt (hp : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hdiv : ¬ Summable p) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (bad : Finset ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, Disjoint s bad ∧ (∏ v ∈ s, (1 - (1 - ρ ^ 2) * p v)) < ε := by
  classical
  obtain ⟨s,hs⟩ := ((tendsto_slice_product_sdiff hp hp1 hdiv hρ hρ1 bad).eventually
    (gt_mem_nhds hε)).exists
  exact ⟨s \ bad, Finset.sdiff_disjoint, hs⟩

end Manin
