import Manin.UnitaryContinuousH1
import Mathlib.LinearAlgebra.Isomorphisms

/-! §8, v1 lines 3094–3099. Continuous degree-one cohomology for a compact
group acting through a discrete quotient on a discrete torsion-free lattice. -/

namespace Manin

open groupCohomology

variable {Γ G : Type} [Group Γ] [Group G] (q : Γ →* G) (A : Rep ℤ G)
  [TopologicalSpace Γ] [TopologicalSpace A] [DiscreteTopology A]

/-- Continuous crossed homomorphisms for the action through `q`. -/
noncomputable def unitaryContinuousOneCocycles : Submodule ℤ (Γ → A) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = A.ρ (q x) (f y) + f x}
  zero_mem' := ⟨continuous_const, fun x y ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hfc⟩ ⟨hg, hgc⟩
    refine ⟨(continuous_of_discreteTopology (f := fun p : A × A ↦ p.1 + p.2)).comp
      (hf.prodMk hg), fun x y ↦ ?_⟩
    simp only [Pi.add_apply, hfc, hgc, map_add]
    abel
  smul_mem' := by
    rintro n f ⟨hf, hfc⟩
    refine ⟨(continuous_of_discreteTopology (f := fun a : A ↦ n • a)).comp hf, fun x y ↦ ?_⟩
    simp only [Pi.smul_apply, hfc, smul_add, map_zsmul]

/-- The principal continuous crossed homomorphisms, with the sign of `dZero`. -/
noncomputable def unitaryContinuousOneCoboundaries :
    Submodule ℤ (unitaryContinuousOneCocycles q A) where
  carrier := {f | ∃ a : A, ∀ x, A.ρ (q x) a - a = f.val x}
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun x ↦ ?_⟩
    change A.ρ (q x) (a + b) - (a + b) = f.val x + g.val x
    rw [map_add, ← ha, ← hb]
    abel
  smul_mem' := by
    rintro n f ⟨a, ha⟩
    refine ⟨n • a, fun x ↦ ?_⟩
    change A.ρ (q x) (n • a) - n • a = n • f.val x
    rw [map_zsmul, ← ha, smul_sub]

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Inflation of crossed homomorphisms along a continuous map to a discrete group. -/
noncomputable def unitaryContinuousOnePullback (hq : Continuous q) :
    oneCocycles A →ₗ[ℤ] unitaryContinuousOneCocycles q A where
  toFun c := ⟨⇑c ∘ q, unitary_continuous_cocycle_pullback q A hq c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CompactSpace Γ] [IsAddTorsionFree A]

/-- Pullback is bijective by unique descent of continuous cocycles. -/
theorem unitaryContinuousOnePullback_bijective (hq : Continuous q) (hs : Function.Surjective q) :
    Function.Bijective (unitaryContinuousOnePullback q A hq) := by
  constructor
  · intro c d h
    apply oneCocycles_ext
    intro g
    obtain ⟨x, rfl⟩ := hs g
    exact congrArg (fun f : unitaryContinuousOneCocycles q A ↦ f.val x) h
  · intro f
    obtain ⟨c, hc, _⟩ := unitary_continuous_cocycle_descend q A hs f.property.1 f.property.2
    exact ⟨c, Subtype.ext (funext hc)⟩

/-- Descent followed by the degree-one cohomology projection has precisely the
continuous coboundaries as its kernel. -/
noncomputable def unitaryContinuousH1Equiv (hq : Continuous q) (hs : Function.Surjective q) :
    (unitaryContinuousOneCocycles q A ⧸ unitaryContinuousOneCoboundaries q A) ≃ₗ[ℤ] H1 A := by
  let e := LinearEquiv.ofBijective (unitaryContinuousOnePullback q A hq)
    (unitaryContinuousOnePullback_bijective q A hq hs)
  let π : oneCocycles A →+ H1 A := AddMonoidHom.mk' (H1π A) (map_add (H1π A).hom)
  let p := π.toIntLinearMap.comp e.symm.toLinearMap
  have hk : unitaryContinuousOneCoboundaries q A = LinearMap.ker p := by
    ext f
    obtain ⟨c, rfl⟩ := e.surjective f
    rw [LinearMap.mem_ker]
    change (∃ a : A, ∀ x, A.ρ (q x) a - a = c (q x)) ↔ H1π A (e.symm (e c)) = 0
    rw [e.symm_apply_apply, H1π_eq_zero_iff, unitary_continuous_cocycle_coboundary_iff q A hs]
  have hp : Function.Surjective p := by
    have hπ : Function.Surjective (H1π A) := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance
    exact hπ.comp e.symm.surjective
  exact (Submodule.quotEquivOfEq _ _ hk).trans (p.quotKerEquivOfSurjective hp)

/-- On an inflated cocycle the comparison sends its class to the original class. -/
theorem unitaryContinuousH1Equiv_pullback (hq : Continuous q) (hs : Function.Surjective q)
    (c : oneCocycles A) :
    unitaryContinuousH1Equiv q A hq hs
      ((unitaryContinuousOneCoboundaries q A).mkQ (unitaryContinuousOnePullback q A hq c)) =
      H1π A c := by
  let e := LinearEquiv.ofBijective (unitaryContinuousOnePullback q A hq)
    (unitaryContinuousOnePullback_bijective q A hq hs)
  change H1π A (e.symm (e c)) = H1π A c
  rw [e.symm_apply_apply]

end Manin
