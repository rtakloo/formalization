import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Compactness.Compact

/-! Theorem 10.1. Pull a compact set back to the discrete rational
lattice using the adelic section. -/
namespace Manin
open Set

theorem big_section_finite {G R Y T : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TopologicalSpace Y]
    (i : R → G) (Δ : Subgroup G) [DiscreteTopology Δ] (hi : Function.Injective i)
    (hΔ : ∀ r, i r ∈ Δ) (j : T → Y) (s : T → R) (hs : Function.Injective s)
    (σ : Y → G) (hc : Continuous σ) (he : ∀ t, σ (j t) = i (s t)) :
    ∀ C, IsCompact C → (j ⁻¹' C).Finite := by
  intro C hC
  let a : T → Δ := fun t => ⟨i (s t),hΔ _⟩
  have ha : Function.Injective a :=
    fun _ _ h => hs (hi (congrArg Subtype.val h))
  have hd : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discrete
  have hf := (hd.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.image hc)).finite_of_discrete
  refine (hf.preimage ha.injOn).subset fun t ht => ?_
  exact ⟨j t,ht,he t⟩

end Manin
