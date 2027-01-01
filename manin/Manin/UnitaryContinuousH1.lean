import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RepresentationTheory.GroupCohomology.LowDegree
import Mathlib.Topology.Compactness.Compact

/-! §§2, 7 and 8 (v1 lines 866–877, 1270–1273, 2407–2410, 2577–2580 and
3094–3099). Continuous degree-one cocycles for a compact group acting on
a discrete torsion-free lattice through a finite quotient. -/

namespace Manin

open groupCohomology

variable {Γ G : Type} [Group Γ] [Group G] (q : Γ →* G) (A : Rep ℤ G)

section Descent

variable [TopologicalSpace Γ] [CompactSpace Γ] [TopologicalSpace A] [DiscreteTopology A]
  [IsAddTorsionFree A] {f : Γ → A}

/-- On the kernel the cocycle takes powers to multiples. Its compact image
is finite, so every such value has finite additive order. -/
theorem unitary_continuous_cocycle_kernel (hf : Continuous f)
    (h : ∀ x y, f (x * y) = A.ρ (q x) (f y) + f x) (x : Γ) (hx : q x = 1) :
    f x = 0 := by
  have hp (n : ℕ) : f (x ^ n) = n • f x := by
    induction n with
    | zero =>
      simpa only [pow_zero, zero_smul, one_mul, map_one, Module.End.one_apply,
        left_eq_add] using h 1 1
    | succ n ih =>
      rw [pow_succ, h, map_pow, hx, one_pow, map_one, ih]
      exact (succ_nsmul' (f x) n).symm
  have hm : (AddSubmonoid.multiples (f x) : Set A).Finite := by
    refine (isCompact_range hf).finite_of_discrete.subset ?_
    intro a ha
    obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp ha
    exact ⟨x ^ n, hp n⟩
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (finite_multiples.mp hm)
  exact nsmul_right_injective hn.ne' (hz.trans (nsmul_zero _).symm)

/-- A continuous crossed homomorphism descends uniquely to the quotient
through which the action factors. -/
theorem unitary_continuous_cocycle_descend (hq : Function.Surjective q) (hf : Continuous f)
    (h : ∀ x y, f (x * y) = A.ρ (q x) (f y) + f x) :
    ∃! c : oneCocycles A, ∀ x, c (q x) = f x := by
  have he : f.FactorsThrough q := by
    intro x y hxy
    have hk := unitary_continuous_cocycle_kernel q A hf h (x⁻¹ * y)
      (by rw [map_mul, map_inv, hxy, inv_mul_cancel])
    rw [← mul_inv_cancel_left x y, h, hk, map_zero, zero_add]
  obtain ⟨c, hc⟩ := (Function.factorsThrough_iff f).mp he
  have hcoc : c ∈ oneCocycles A := by
    apply (mem_oneCocycles_iff c).mpr
    intro g k
    obtain ⟨x, rfl⟩ := hq g
    obtain ⟨y, rfl⟩ := hq k
    rw [← map_mul]
    simpa only [hc, Function.comp_apply] using h x y
  refine ⟨⟨c, hcoc⟩, fun x ↦ (congrFun hc x).symm, ?_⟩
  intro d hd
  apply oneCocycles_ext
  intro g
  obtain ⟨x, rfl⟩ := hq g
  exact (hd x).trans (congrFun hc x)

end Descent

/-- Pullback along a continuous quotient map to a discrete group gives a
continuous crossed homomorphism. -/
theorem unitary_continuous_cocycle_pullback [TopologicalSpace Γ] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace A] (hq : Continuous q) (c : oneCocycles A) :
    Continuous (⇑c ∘ q) ∧ ∀ x y, c (q (x * y)) = A.ρ (q x) (c (q y)) + c (q x) := by
  refine ⟨continuous_of_discreteTopology.comp hq, fun x y ↦ ?_⟩
  rw [map_mul]
  exact (mem_oneCocycles_iff _).mp c.property (q x) (q y)

/-- Pullback preserves and reflects coboundaries, with the same witness. -/
theorem unitary_continuous_cocycle_coboundary_iff (hq : Function.Surjective q)
    (c : oneCocycles A) :
    ⇑c ∈ oneCoboundaries A ↔ ∃ a : A, ∀ x, A.ρ (q x) a - a = c (q x) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun x ↦ (dZero_apply A a (q x)).symm.trans (congrFun ha (q x))⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun g ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hq g
    rw [dZero_apply, ha]

end Manin
