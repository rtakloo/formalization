import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.LocallyCompact

/-! §4. The periodization of a continuous compactly supported weight by a
closed discrete subgroup. Its global bound does not require local compactness. -/

namespace Manin

open Set Filter Topology

variable {K : Type*} [Group K]

/-- The sum of the left translates used to smooth the group average. -/
noncomputable def periodize (Γ : Subgroup K) (f : K → ℝ) (g : K) : ℝ :=
  ∑' γ : Γ, f ((γ : K) * g)

theorem periodize_mul_left (Γ : Subgroup K) (f : K → ℝ) (δ : Γ) (g : K) :
    periodize Γ f ((δ : K) * g) = periodize Γ f g := by
  simpa only [periodize, ← mul_assoc] using
    (Equiv.mulRight δ).tsum_eq (fun γ : Γ => f ((γ : K) * g))

theorem periodize_inv_tsum (Γ : Subgroup K) (f : K → ℝ) (g : K) :
    (∑' γ : Γ, f ((γ : K)⁻¹ * g)) = periodize Γ f g :=
  (Equiv.inv Γ).tsum_eq (fun γ : Γ => f ((γ : K) * g))

theorem periodize_nonneg (Γ : Subgroup K) {f : K → ℝ} (hf : ∀ x, 0 ≤ f x) (g : K) :
    0 ≤ periodize Γ f g :=
  tsum_nonneg fun _ => hf _

/-- Right invariance under a level subgroup passes to the periodization. -/
theorem periodize_mul_right (Γ : Subgroup K) {H : Subgroup K} {f : K → ℝ}
    (hf : ∀ x, ∀ u ∈ H, f (x * u) = f x) (g : K) {u : K} (hu : u ∈ H) :
    periodize Γ f (g * u) = periodize Γ f g := by
  unfold periodize
  exact tsum_congr fun γ => by rw [← mul_assoc, hf _ u hu]

variable [TopologicalSpace K] [IsTopologicalGroup K]
  {Γ : Subgroup K} [DiscreteTopology Γ] {f : K → ℝ}

/-- All translates contributing on a compact set come from a single finite set. -/
theorem periodize_eq_sum_on (hΓ : IsClosed (Γ : Set K)) (hk : HasCompactSupport f)
    {L : Set K} (hL : IsCompact L) :
    ∃ s : Finset Γ, ∀ g ∈ L, (Function.support fun γ : Γ => f ((γ : K) * g)) ⊆ ↑s ∧
      periodize Γ f g = ∑ γ ∈ s, f ((γ : K) * g) := by
  classical
  have hT : IsCompact (tsupport f) := hk
  have hc := (hT.prod hL).image continuous_div'
  have hfin := (hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage hc).finite_of_discrete
  refine ⟨hfin.toFinset, fun g hg => ?_⟩
  have hs : (Function.support fun γ : Γ => f ((γ : K) * g)) ⊆ ↑hfin.toFinset := by
    intro γ hγ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨((γ : K) * g, g), ⟨subset_closure hγ, hg⟩, mul_div_cancel_right _ _⟩
  exact ⟨hs, tsum_eq_sum fun γ hγ => Classical.byContradiction fun hn => hγ (hs hn)⟩

theorem finite_periodize_support (hΓ : IsClosed (Γ : Set K)) (hk : HasCompactSupport f)
    (g : K) : (Function.support fun γ : Γ => f ((γ : K) * g)).Finite := by
  obtain ⟨s, hs⟩ := periodize_eq_sum_on hΓ hk (isCompact_singleton (x := g))
  exact s.finite_toSet.subset (hs g (mem_singleton g)).1

/-- Every orbit with a contributing translate meets the compact support.
There the periodization agrees with one fixed finite continuous sum. -/
theorem periodize_bounded (hΓ : IsClosed (Γ : Set K)) (hf : Continuous f)
    (hk : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g, ‖periodize Γ f g‖ ≤ M := by
  have hT : IsCompact (tsupport f) := hk
  obtain ⟨s, hs⟩ := periodize_eq_sum_on hΓ hk hT
  have hc : Continuous (fun g => ∑ γ ∈ s, f ((γ : K) * g)) :=
    continuous_finset_sum _ fun γ _ => hf.comp (continuous_const.mul continuous_id)
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun g => ?_⟩
  by_cases h : ∃ γ : Γ, f ((γ : K) * g) ≠ 0
  · obtain ⟨γ, hγ⟩ := h
    have hg : (γ : K) * g ∈ tsupport f := subset_closure hγ
    rw [← periodize_mul_left Γ f γ g, (hs _ hg).2]
    exact (hM _ hg).trans (le_max_left _ _)
  · push_neg at h
    simp [periodize, h]

theorem continuous_periodize [WeaklyLocallyCompactSpace K] (hΓ : IsClosed (Γ : Set K))
    (hf : Continuous f) (hk : HasCompactSupport f) : Continuous (periodize Γ f) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨L, hL, hn⟩ := exists_compact_mem_nhds g
  obtain ⟨s, hs⟩ := periodize_eq_sum_on hΓ hk hL
  have hc : Continuous (fun g => ∑ γ ∈ s, f ((γ : K) * g)) :=
    continuous_finset_sum _ fun γ _ => hf.comp (continuous_const.mul continuous_id)
  apply hc.continuousAt.congr
  filter_upwards [hn] with x hx
  exact (hs x hx).2.symm

end Manin
