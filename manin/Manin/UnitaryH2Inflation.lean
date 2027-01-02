import Manin.UnitaryContinuousH1

/-! Example 9.3 (v1 lines 3107–3110). Reflection of degree-two coboundaries under inflation
for a discrete torsion-free lattice. The global and local Galois applications require
the corresponding quotient maps and the cohomological identifications. -/

namespace Manin

open groupCohomology

variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace Γ] [CompactSpace Γ]
  [TopologicalSpace G] [DiscreteTopology G] (q : Γ →* G) (A : Rep ℤ G)
  [TopologicalSpace A] [DiscreteTopology A] [IsAddTorsionFree A]

/-- If the inflated cocycle is the coboundary of a continuous cochain, its class
on the quotient vanishes. The primitive on the kernel has constant value
`c (1, 1)`, allowing unnormalized cocycles. -/
theorem unitary_h2_inflation_eq_zero (hq : Function.Surjective q) (hc : Continuous q)
    (c : twoCocycles A) {f : Γ → A} (hf : Continuous f)
    (h : ∀ x y, A.ρ (q x) (f y) - f (x * y) + f x = c (q x, q y)) :
    H2π A c = 0 := by
  have h₁ : f 1 = c (1, 1) := by
    simpa only [map_one, Module.End.one_apply, one_mul, sub_self, zero_add] using h 1 1
  have hmul (x y : Γ) (hy : q y = 1) :
      f (x * y) = A.ρ (q x) (f y - f 1) + f x := by
    have he := h x y
    rw [hy, twoCocycles_map_one_snd, ← h₁, sub_add_eq_add_sub, sub_eq_iff_eq_add] at he
    rw [map_sub, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm, ← he]
  have hclosed : IsClosed (q.ker : Set Γ) := (isClosed_discrete {1}).preimage hc
  letI : CompactSpace q.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  let p := q.comp q.ker.subtype
  have hp (x : q.ker) : p x = 1 := x.property
  have hg : Continuous (fun x : q.ker ↦ f x - f 1) :=
    (continuous_of_discreteTopology (f := fun a : A ↦ a - f 1)).comp
      (hf.comp continuous_subtype_val)
  have hcross (x y : q.ker) :
      f (↑(x * y)) - f 1 = A.ρ (p x) (f y - f 1) + (f x - f 1) := by
    change f (↑x * ↑y) - f 1 = _
    rw [hmul _ _ y.property, add_sub_assoc]
    rfl
  have he : f.FactorsThrough q := by
    intro x y hxy
    have hk : q (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    let k : q.ker := ⟨x⁻¹ * y, hk⟩
    have hz : f (x⁻¹ * y) - f 1 = 0 :=
      unitary_continuous_cocycle_kernel p A hg hcross k (hp k)
    rw [← mul_inv_cancel_left x y, hmul x _ hk, hz, map_zero, zero_add]
  obtain ⟨b, hb⟩ := (Function.factorsThrough_iff f).mp he
  apply (H2π_eq_zero_iff c).mpr
  refine ⟨b, funext ?_⟩
  rintro ⟨g, k⟩
  obtain ⟨x, rfl⟩ := hq g
  obtain ⟨y, rfl⟩ := hq k
  rw [dOne_apply, ← map_mul]
  simpa only [hb, Function.comp_apply] using h x y

/-- Vanishing of a quotient class is equivalent to the existence of a continuous
primitive for its inflation. -/
theorem unitary_h2_inflation_eq_zero_iff (hq : Function.Surjective q) (hc : Continuous q)
    (c : twoCocycles A) :
    H2π A c = 0 ↔ ∃ f : Γ → A, Continuous f ∧
      ∀ x y, A.ρ (q x) (f y) - f (x * y) + f x = c (q x, q y) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (H2π_eq_zero_iff c).mp h
    refine ⟨b ∘ q, continuous_of_discreteTopology.comp hc, fun x y ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul]
    exact (dOne_apply A b (q x, q y)).symm.trans (congrFun hb (q x, q y))
  · rintro ⟨f, hf, h⟩
    exact unitary_h2_inflation_eq_zero q A hq hc c hf h

/-- For a local quotient onto a decomposition group, the restriction of the
finite cocycle represents zero precisely when its local inflation has a continuous
primitive. The restricted representative is specified by `hres`. -/
theorem unitary_h2_local_restriction_eq_zero_iff (D : Subgroup G) (qv : Γ →* D)
    (hqv : Function.Surjective qv) (hcv : Continuous qv)
    (c : twoCocycles A) (cD : twoCocycles ((Action.res _ D.subtype).obj A))
    (hres : ∀ g k : D, cD (g, k) = c (g, k)) :
    H2π _ cD = 0 ↔ ∃ f : Γ → A, Continuous f ∧
      ∀ x y, A.ρ (qv x) (f y) - f (x * y) + f x = c (qv x, qv y) := by
  let B : Rep ℤ D := (Action.res _ D.subtype).obj A
  letI : TopologicalSpace B := ‹TopologicalSpace A›
  letI : DiscreteTopology B := ‹DiscreteTopology A›
  letI : IsAddTorsionFree B := ‹IsAddTorsionFree A›
  rw [unitary_h2_inflation_eq_zero_iff qv B hqv hcv cD]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun x y ↦ (h x y).trans (hres (qv x) (qv y))⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun x y ↦ (h x y).trans (hres (qv x) (qv y)).symm⟩

end Manin
