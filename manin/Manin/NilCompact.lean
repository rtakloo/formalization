import Manin.ComplexGroup

/-! Corollary 6.4. Compact support from a compact quotient and the group height window. -/

namespace Manin

open Set Topology

variable {G X : Type*} [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    [TopologicalSpace X] [CompactSpace X] {p : G → X}

/-- A compact family of representatives for an open surjection onto a compact space. -/
theorem exists_nil_compact_cover (hp : IsOpenMap p) (hsurj : Function.Surjective p) :
    ∃ L : Set G, IsCompact L ∧ p '' L = univ := by
  choose K hK hn using fun g : G => exists_compact_mem_nhds g
  let U := fun g => p '' interior (K g)
  have ho : ∀ g, IsOpen (U g) := fun g => hp _ isOpen_interior
  have hcov : univ ⊆ ⋃ g, U g := by
    intro x _
    obtain ⟨g, rfl⟩ := hsurj x
    exact mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hn g), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨⋃ g ∈ s, K g, s.isCompact_biUnion (fun g _ => hK g), eq_univ_of_forall fun x => ?_⟩
  obtain ⟨g, hg, y, hy, rfl⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨y, mem_iUnion₂.mpr ⟨g, hg, interior_subset hy⟩, rfl⟩

variable [Group G] [IsTopologicalGroup G]
    {A V : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    (H : GroupHeight D κ u ξ) (hp : IsOpenMap p) (hsurj : Function.Surjective p)
    (hfiber : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')

include H hp hsurj hfiber

/-- A height cutoff restricts the support to finitely many translates of a compact set. -/
theorem hasCompactSupport_groupHeight_test {E : Type*} [Zero E] {ψ : V → ℝ}
    (hc : HasCompactSupport ψ) (t : V) {f : G → E}
    (hf : ∀ g, ψ (u g - t) = 0 → f g = 0) : HasCompactSupport f := by
  obtain ⟨L, hL, hcov⟩ := exists_nil_compact_cover hp hsurj
  obtain ⟨s, hs⟩ := groupHeight_window H hL hc t
  let T := fun γ : Γ => (fun g : G => (γ : G) * g) '' L
  have hT : ∀ γ, IsCompact (T γ) := fun γ => hL.image (continuous_const.mul continuous_id)
  refine HasCompactSupport.intro (s.isCompact_biUnion (fun γ _ => hT γ)) ?_
  intro g hg
  have hpg : p g ∈ p '' L := hcov.symm ▸ mem_univ (p g)
  obtain ⟨k, hk, heq⟩ := hpg
  obtain ⟨γ, rfl⟩ := hfiber k g heq
  apply hf
  apply hs k hk γ
  intro hγ
  exact hg (mem_iUnion₂.mpr ⟨γ, hγ, k, hk, rfl⟩)

/-- The translated complex group weight has compact support for every height center. -/
theorem hasCompactSupport_groupWeight (φ : A → ℂ) {ψ : V → ℂ}
    (hc : HasCompactSupport ψ) (t : V) :
    HasCompactSupport (groupWeight κ u ξ φ ψ t) := by
  refine hasCompactSupport_groupHeight_test H hp hsurj hfiber hc.norm t ?_
  intro g hg
  simp [groupWeight, norm_eq_zero.mp hg]

end Manin
