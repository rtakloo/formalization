import Manin.BigSmoothing
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Proposition 11.2. Removal of a proper closed subset uses just one
compact local model in which its closure has measure zero. -/

namespace Manin

open MeasureTheory Set Filter Topology

variable {X Γ : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] [Measure.OuterRegular P]
    {Z : Set X}

theorem big_remove_bump (hZ : IsClosed Z) (hz : P Z = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Z, f x = 1) ∧ (∫ x, f x ∂P) < ε := by
  obtain ⟨U,hU,ho,hm⟩ := Z.exists_isOpen_lt_of_lt (μ := P) (ENNReal.ofReal ε)
    (by rw [hz]; exact ENNReal.ofReal_pos.mpr he)
  obtain ⟨f,hf,h0,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hZ.isCompact
    ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hU)
  refine ⟨f,f.continuous,hb,fun _ hx => hf hx,?_⟩
  apply lt_of_le_of_lt _ (show P.real U < ε from ENNReal.toReal_lt_of_lt_ofReal hm)
  rw [← integral_indicator_one ho.measurableSet]
  apply integral_mono (f.continuous.integrable_of_hasCompactSupport hc)
    ((integrable_const (1 : ℝ)).indicator ho.measurableSet)
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact (hb x).2
  · rw [indicator_of_not_mem hx]
    exact le_of_eq (h0 hx)

theorem big_filter_lower {Y : Type*} {S : Set Y} (y : Γ → Y)
    (keep : Γ → Prop) [DecidablePred keep] (hd : ∀ γ, ¬ keep γ → y γ ∈ S)
    {f : Y → ℝ} (hf : ∀ x, 0 ≤ f x) (hz : ∀ x ∈ S, f x = 1) (s : Finset Γ) :
    (s.card : ℝ) - (∑ γ ∈ s, f (y γ)) ≤ ((s.filter keep).card : ℝ) := by
  have h : (∑ γ ∈ s, (1 - f (y γ))) ≤ ∑ γ ∈ s, if keep γ then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro γ _
    by_cases hγ : keep γ
    · rw [if_pos hγ]
      exact sub_le_self _ (hf _)
    · simp [hγ,hz _ (hd γ hγ)]
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_boole]
    using h

theorem big_remove (hZ : IsClosed Z) (hz : P Z = 0)
    (y : Γ → X) (keep : Γ → Prop) [DecidablePred keep] (hd : ∀ γ, ¬ keep γ → y γ ∈ Z)
    (W : ℝ → Finset Γ) {V : ℝ → ℝ} (hv : ∀ᶠ B in atTop, 0 < V B)
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun B => (∑ γ ∈ W B, f (y γ)) / V B) atTop (𝓝 (∫ x, f x ∂P))) :
    Tendsto (fun B => (((W B).filter keep).card : ℝ) / V B) atTop (𝓝 1) := by
  have h1 : Tendsto (fun B => ((W B).card : ℝ) / V B) atTop (𝓝 1) := by
    simpa using h (fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨f,hc,hb,hf,he⟩ := big_remove_bump P hZ hz (sub_pos.mpr hr)
    have hh := h1.sub (h f hc hb)
    have ht : r < 1 - ∫ x, f x ∂P := by linarith
    filter_upwards [hv,hh.eventually (lt_mem_nhds ht)] with B hp hB
    apply lt_of_lt_of_le hB
    change ((W B).card : ℝ) / V B - (∑ γ ∈ W B, f (y γ)) / V B ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (big_filter_lower y keep hd (fun x => (hb x).1) hf _) hp.le
  · intro r hr
    filter_upwards [hv,h1.eventually (gt_mem_nhds hr)] with B hp hB
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hp.le) hB

end Manin
