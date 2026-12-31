import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.ContinuousMap.Basic

/-! Corollary 6.4, finite support and continuity of periodizations on a left quotient. -/

namespace Manin

open Filter Set Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (hΓ : IsClosed (Γ : Set G))

include hΓ

/-- A single finite set of translates suffices for every argument in a compact set. -/
theorem nil_finite_translates [Zero E] {f : G → E} (hc : HasCompactSupport f)
    {L : Set G} (hL : IsCompact L) :
    ∃ t : Finset Γ, ∀ g ∈ L, ∀ γ : Γ, γ ∉ t → f (γ • g) = 0 := by
  classical
  letI : ProperlyDiscontinuousSMul Γ G :=
    Γ.properlyDiscontinuousSMul_of_tendsto_cofinite
      (hΓ.tendsto_coe_cofinite_of_discreteTopology inferInstance)
  have hfin := finite_disjoint_inter_image (Γ := Γ) hL hc.isCompact
  refine ⟨hfin.toFinset, fun g hg γ hγ => ?_⟩
  by_contra hne
  apply hγ
  rw [hfin.mem_toFinset]
  exact Set.Nonempty.ne_empty ⟨γ • g, ⟨g, hg, rfl⟩, subset_closure (show γ • g ∈ Function.support f from hne)⟩

variable [AddCommMonoid E] [TopologicalSpace E] {f : G → E}

/-- In particular, a box majorant need not be continuous to give a summable series. -/
theorem nil_periodization_summable (hc : HasCompactSupport f) (g : G) :
    Summable fun γ : Γ => f (γ • g) := by
  obtain ⟨t, ht⟩ := nil_finite_translates Γ hΓ hc (isCompact_singleton (x := g))
  exact summable_of_ne_finset_zero (s := t) (ht g (mem_singleton g))

variable [ContinuousAdd E] [LocallyCompactSpace G]

/-- The locally finite series of continuous functions is continuous. -/
theorem nil_periodization_continuous (hc : HasCompactSupport f) (hf : Continuous f) :
    Continuous fun g => ∑' γ : Γ, f (γ • g) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨L, hL, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨t, ht⟩ := nil_finite_translates Γ hΓ hc hL
  have hsum : Continuous (fun x : G => ∑ γ ∈ t, f (γ • x)) :=
    continuous_finset_sum _ fun γ _ => hf.comp (continuous_const.mul continuous_id)
  refine hsum.continuousAt.congr ?_
  filter_upwards [hg] with x hx
  exact (tsum_eq_sum (ht x hx)).symm

/-- A continuous periodization descends along a quotient whose fibres are orbits. -/
theorem exists_nil_periodization [T2Space E] (hc : HasCompactSupport f) (hf : Continuous f)
    {X : Type*} [TopologicalSpace X] {q : G → X} (hq : IsQuotientMap q)
    (hfiber : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g') :
    ∃ P : X → E, Continuous P ∧ ∀ g, P (q g) = ∑' γ : Γ, f (γ • g) := by
  let p : C(G, E) := ⟨_, nil_periodization_continuous Γ hΓ hc hf⟩
  let Q : C(G, X) := ⟨q, hq.continuous⟩
  have hQ : IsQuotientMap Q := hq
  have hfac : Function.FactorsThrough p Q := by
    intro g g' h
    obtain ⟨γ, rfl⟩ := hfiber g g' h
    change (∑' δ : Γ, f (δ • g)) = ∑' δ : Γ, f (δ • γ • g)
    simp_rw [← mul_smul]
    exact ((Equiv.mulRight γ).tsum_eq (fun δ : Γ => f (δ • g))).symm
  refine ⟨hQ.lift p hfac, (hQ.lift p hfac).continuous, fun g => ?_⟩
  exact DFunLike.congr_fun (hQ.lift_comp p hfac) g

end Manin
