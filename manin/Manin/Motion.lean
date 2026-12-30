import Manin.Specialization
import Mathlib.Topology.Compactness.LocallyCompact

/-! Lemma 4.1, p. 27. A finite list of local metric ratios on each compact
set suffices. The construction from adelic metrics and integral models
is separate. Indices can encode both the place and the basis coordinate. -/

namespace Manin

open Set Filter Topology MeasureTheory

variable {P A V K : Type*} [TopologicalSpace A] [TopologicalSpace K] [Monoid K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On any compact part of the translating group, the height change is a
finite sum of logarithms of positive continuous ratios evaluated at x⋅g.
Signs are absorbed in the vectors of the chosen coordinate system. -/
def LocalMetricRatios (h : K → P → V) (orbit : K → P → A) : Prop :=
  ∀ L : Set K, IsCompact L →
    ∃ (n : ℕ) (v : Fin n → V) (ρ : Fin n → K × A → ℝ),
      (∀ i, Continuous (ρ i)) ∧ (∀ i z, 0 < ρ i z) ∧ (∀ i y, ρ i (1, y) = 1) ∧
      ∀ k ∈ L, ∀ g x, h (g*k) x - h g x = ∑ i, Real.log (ρ i (k, orbit g x)) • v i

variable {h : K → P → V} {orbit : K → P → A}

/-- Package the local norm ratios as one continuous displacement on a compact range. -/
theorem displacement_of_ratios (hr : LocalMetricRatios h orbit) {L : Set K} (hL : IsCompact L) :
    ∃ F : K × A → V, Continuous F ∧ (∀ y, F (1, y) = 0) ∧
      ∀ k ∈ L, ∀ g x, h (g*k) x - h g x = F (k, orbit g x) := by
  obtain ⟨n, v, ρ, hc, hp, he, hd⟩ := hr L hL
  refine ⟨fun z => ∑ i, Real.log (ρ i z) • v i, ?_, ?_, hd⟩
  · exact continuous_finset_sum _ fun i _ =>
      ((hc i).log (fun z => (hp i z).ne')).smul continuous_const
  · intro y
    simp [he]

variable [CompactSpace A]

/-- The neighborhood of the identity works for every g and every rational point. -/
theorem uniform_variation_of_ratios [LocallyCompactSpace K] (hr : LocalMetricRatios h orbit)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ g x, ‖h (g*k) x - h g x‖ < ε := by
  obtain ⟨L, hL, hN⟩ := exists_compact_mem_nhds (1 : K)
  obtain ⟨F, hf, he, hd⟩ := displacement_of_ratios hr hL
  have hu : ∀ᶠ k in 𝓝 (1 : K), ∀ y ∈ (univ : Set A), ‖F (k, y)‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    exact (hf.norm.tendsto (1, y)).eventually (gt_mem_nhds (by simpa [he] using hε))
  filter_upwards [hN, hu] with k hk hky g x
  rw [hd k hk g x]
  exact hky _ (mem_univ _)

/-- The second assertion of Lemma 4.1. -/
theorem bounded_variation_of_ratios (hr : LocalMetricRatios h orbit)
    {L : Set K} (hL : IsCompact L) :
    ∃ R : ℝ, ∀ k ∈ L, ∀ g x, ‖h (g*k) x - h g x‖ ≤ R := by
  obtain ⟨F, hf, _, hd⟩ := displacement_of_ratios hr hL
  obtain ⟨R, hR⟩ := (hL.prod isCompact_univ).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨R, fun k hk g x => ?_⟩
  rw [hd k hk g x]
  exact hR _ ⟨hk, mem_univ _⟩

/-- Specialize at g = 1 on the support of a fixed smoothing measure. -/
theorem motion_of_ratios [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace V]
    {D : CountingData P A V} (hr : LocalMetricRatios h orbit)
    (h1 : ∀ x, h 1 x = D.multiheight x) {μ : Measure K} {L : Set K}
    (hL : IsCompact L) (hs : ∀ᵐ k ∂μ, k ∈ L) :
    ∃ R : ℝ, ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R := by
  obtain ⟨R, hR⟩ := bounded_variation_of_ratios hr hL
  refine ⟨R, ?_⟩
  filter_upwards [hs] with k hk x
  simpa only [one_mul, h1] using hR k hk 1 x

end Manin
