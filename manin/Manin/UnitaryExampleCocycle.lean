import Manin.ExampleKernel
import Manin.UnitaryExampleLattice
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

/-! Example 9.4. Compute the order of continuous first cohomology
directly for a compact group acting on the discrete Picard lattice
by permutations of the two rulings. The action can have a kernel
of any size. -/

namespace Manin

variable {G : Type*} [Group G]

variable [TopologicalSpace G]
    (act : G → ((ℤ × ℤ) × ℤ) →+ ((ℤ × ℤ) × ℤ))

/-- Local constancy expresses continuity for the discrete target. -/
noncomputable def unitary_example_cocycles : Set (G → (ℤ × ℤ) × ℤ) :=
  {f | IsLocallyConstant f ∧ ∀ g h, f (g*h) = f g + act g (f h)}

/-- Equivalence of cocycles modulo principal crossed homomorphisms. -/
noncomputable def unitary_example_classes : Setoid ↥(unitary_example_cocycles act) where
  r f g := ∃ v, ∀ s, f.val s - g.val s = act s v - v
  iseqv := by
    constructor
    · intro f
      exact ⟨0,fun s => by simp⟩
    · rintro f g ⟨v,hv⟩
      refine ⟨-v,fun s => ?_⟩
      rw [map_neg,← neg_sub (f.val s) (g.val s),hv]
      abel
    · rintro f g h ⟨v,hv⟩ ⟨w,hw⟩
      refine ⟨v+w,fun s => ?_⟩
      rw [map_add,← sub_add_sub_cancel (f.val s) (g.val s) (h.val s),hv,hw]
      abel

variable [CompactSpace G]
    (hmul : ∀ g h x, act (g*h) x = act g (act h x))
    (hswap : ∀ g, (∀ x, act g x = x) ∨ (∀ x, act g x = (x.1.swap,x.2)))

include hmul hswap

theorem unitary_example_cocycle {f : G → (ℤ × ℤ) × ℤ}
    (hf : f ∈ unitary_example_cocycles act) :
    ∃ v, ∀ g, f g = act g v - v := by
  obtain ⟨hloc,hcross⟩ := hf
  have hker (g : G) (hg : ∀ x, act g x = x) : f g = 0 :=
    example_cocycle_kernel hloc.range_finite g fun x => by rw [hcross,hg]
  by_cases h : ∃ s, ∀ x, act s x = (x.1.swap,x.2)
  · obtain ⟨s,hs⟩ := h
    have hz (g : G) (hg : ∀ x, act g x = (x.1.swap,x.2)) :
        f g + ((f s).1.swap,(f s).2) = 0 := by
      have hgs := hker (g*s) (fun x => by simp only [hmul,hs,hg,Prod.swap_swap,Prod.mk.eta])
      rwa [hcross,hg] at hgs
    obtain ⟨y,hy⟩ := (unitary_example_coboundary (f s).1 (f s).2).mp (hz s hs)
    refine ⟨(y,0),fun g => ?_⟩
    rcases hswap g with hg | hg
    · rw [hker g hg,hg,sub_self]
    · have he : f g = f s := add_right_cancel ((hz g hg).trans (hz s hs).symm)
      rw [he,hg]
      exact hy
  · refine ⟨0,fun g => ?_⟩
    have hg := (hswap g).resolve_right (fun hg => h ⟨g,hg⟩)
    rw [hker g hg,map_zero,sub_self]

theorem unitary_example_beta :
    Nat.card (Quotient (unitary_example_classes act)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro x y
    refine Quotient.inductionOn₂ x y fun f g => ?_
    apply Quotient.sound
    obtain ⟨v,hv⟩ := unitary_example_cocycle act hmul hswap f.property
    obtain ⟨w,hw⟩ := unitary_example_cocycle act hmul hswap g.property
    refine ⟨v-w,fun s => ?_⟩
    rw [map_sub,hv,hw]
    abel
  · have h0 : (fun _ : G => ((0 : ℤ × ℤ), (0 : ℤ))) ∈ unitary_example_cocycles act := by
      refine ⟨IsLocallyConstant.const _,fun g h => ?_⟩
      change (0 : (ℤ × ℤ) × ℤ) = 0 + act g 0
      rw [map_zero,zero_add]
    exact ⟨Quotient.mk _ ⟨_,h0⟩⟩

end Manin
