import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! Theorem 10.1. Tightness of the normalized counts on the rational
base, together with convergence on every individual fiber, implies
summability of the fiber constants and convergence to their sum. -/
namespace Manin
open Filter Topology

variable {ι Y : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Y → ℝ} {g : ι → ℝ} {c : Y → ℝ}

def BigTight (l : Filter ι) (f : ι → Y → ℝ) (g : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset Y, ∀ᶠ b in l, g b ≤ (∑ y ∈ s, f b y) + ε

variable (h : ∀ y, Tendsto (fun b => f b y) l (𝓝 (c y)))
    (hp : ∀ y, 0 ≤ c y)
    (hsub : ∀ s : Finset Y, ∀ᶠ b in l, ∑ y ∈ s, f b y ≤ g b)
    (ht : BigTight l f g)

include h hp hsub ht in
theorem big_fiber_summable : Summable c := by
  obtain ⟨s,hs⟩ := ht 1 zero_lt_one
  refine summable_of_sum_le (c := (∑ y ∈ s, c y) + 1) hp fun t => ?_
  exact le_of_tendsto_of_tendsto (tendsto_finset_sum t fun y _ => h y)
    ((tendsto_finset_sum s fun y _ => h y).add_const 1)
    ((hsub t).and hs |>.mono fun _ hb => hb.1.trans hb.2)

include h hp hsub ht in
theorem big_fiber_limit : Tendsto g l (𝓝 (∑' y, c y)) := by
  have hc := big_fiber_summable h hp hsub ht
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨s,hs⟩ := (hc.hasSum.eventually (lt_mem_nhds ha)).exists
    exact (((tendsto_finset_sum s fun y _ => h y).eventually (lt_mem_nhds hs)).and
      (hsub s)).mono fun _ hb => lt_of_lt_of_le hb.1 hb.2
  · intro a ha
    let ε := (a - ∑' y, c y) / 2
    obtain ⟨s,hs⟩ := ht ε (by unfold ε; linarith)
    have hu : (∑ y ∈ s, c y) + ε < a := by
      have he := hc.sum_le_tsum s (fun y _ => hp y)
      unfold ε
      linarith
    exact (hs.and (((tendsto_finset_sum s fun y _ => h y).add_const ε).eventually
      (gt_mem_nhds hu))).mono fun _ hb => lt_of_le_of_lt hb.1 hb.2

end Manin
