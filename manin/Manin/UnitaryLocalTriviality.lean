import Manin.UnitaryCyclicRestriction
import Manin.UnitaryFiniteCocycle
import Mathlib.Tactic.Choose

/-! §20, Characters (v1 lines 5755–5762). Finite-place coboundaries
give coboundaries at all places under Frobenius coverage and cyclicity
at infinity. The quotient used for coverage must realize both the action
and the cocycle. The Galois and decomposition groups, Chebotarev coverage
and the comparison with local duality remain application inputs. -/

namespace Manin

open groupCohomology

universe u v

variable {V Γ : Type*} {G : Type u} {M : Type v} [Group G] [Finite G]
  [AddCommGroup M] [DistribMulAction G M]

/-- In a finite group, one representative of each conjugacy class in the
subgroups indexed by S suffices. Each remaining subgroup is cyclic. -/
theorem unitary_finite_local_coboundary_iff {d : G → M} (hd : IsOneCocycle d)
    (D : V → Subgroup G) (S : Set V) (hcyc : ∀ v ∉ S, IsCyclic (D v))
    (hcover : ∀ y : G, ∃ v ∈ S, ∃ f ∈ D v, IsConj f y) :
    (∀ v ∈ S, ∃ m : M, ∀ x ∈ D v, x • m - m = d x) ↔
      ∀ v, ∃ m : M, ∀ x ∈ D v, x • m - m = d x := by
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ S
  · exact h v hv
  choose w hw F hF hconj using hcover
  obtain ⟨m, hm⟩ := unitary_cyclic_restrictions hd (fun y ↦ D (w y)) F hF
    (fun y ↦ ⟨y, hconj y⟩) (fun y ↦ h (w y) (hw y)) (D v) (hcyc v hv)
  exact ⟨m, fun x hx ↦ hm ⟨x, hx⟩⟩

variable [Group Γ] [TopologicalSpace Γ] [TopologicalSpace G] [DiscreteTopology G]
  [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- For a continuous cocycle, apply coverage to the joint finite quotient and
pull each local witness back along the corresponding subgroup map. -/
theorem unitary_continuous_local_coboundary_iff {q : Γ →* G} {c : Γ → M}
    (hq : Continuous q) (hc : Continuous c) (h : ∀ x y, c (x * y) = q x • c y + c x)
    (D : V → Subgroup Γ) (S : Set V) (hcyc : ∀ v ∉ S, IsCyclic (D v))
    (hcover : ∀ {K : Type (max u v)} [Group K] [Finite K] [TopologicalSpace K]
      [DiscreteTopology K] (π : Γ →* K), Continuous π → Function.Surjective π →
        ∀ y : K, ∃ v ∈ S, ∃ f ∈ (D v).map π, IsConj f y) :
    (∀ v ∈ S, ∃ m : M, ∀ x ∈ D v, q x • m - m = c x) ↔
      ∀ v, ∃ m : M, ∀ x ∈ D v, q x • m - m = c x := by
  refine ⟨fun hlocal ↦ ?_, fun hall v _ ↦ hall v⟩
  obtain ⟨K, _, _, _, _, π, p, d, hπ, hsurj, _, _, hd, hlocal_iff⟩ :=
    unitary_finite_cocycle_quotient hq hc h
  letI := DistribMulAction.compHom M p
  have hcyc' (v : V) (hv : v ∉ S) : IsCyclic ((D v).map π) := by
    letI := hcyc v hv
    exact isCyclic_of_surjective (π.subgroupMap (D v)) (π.subgroupMap_surjective (D v))
  have hall := (unitary_finite_local_coboundary_iff hd (fun v ↦ (D v).map π) S hcyc'
    (hcover π hπ hsurj)).mp fun v hv ↦ (hlocal_iff (D v)).mp (hlocal v hv)
  exact fun v ↦ (hlocal_iff (D v)).mpr (hall v)

end Manin
