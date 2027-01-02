import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.RepresentationTheory.GroupCohomology.LowDegree

/-! §§2, 7 and 8 (v1 lines 1256–1275, 2407–2410 and 2578–2580). First
cohomology of the finite quotient acting on an integral lattice. The passage
from continuous Galois cohomology and the geometric identifications are
separate inputs. -/

namespace Manin

open groupCohomology

variable {G : Type} [Group G] [Finite G] (A : Rep ℤ G)

/-- Summing a cocycle over the group gives a coboundary witness for its
multiple by the group order. -/
theorem unitary_lattice_h1_killed (x : H1 A) : Nat.card G • x = 0 := by
  letI := Fintype.ofFinite G
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance x
  change Nat.card G • (H1π A).hom c = 0
  rw [← map_nsmul]
  apply (H1π_eq_zero_iff (Nat.card G • c)).mpr
  refine ⟨-∑ h : G, c h, ?_⟩
  funext g
  have hc : ∀ h : G, c (g * h) = A.ρ g (c h) + c g :=
    (mem_oneCocycles_iff _).mp c.property g
  have hs : (∑ h : G, c h) = (∑ h : G, A.ρ g (c h)) + Nat.card G • c g := by
    rw [← Function.Bijective.sum_comp (Group.mulLeft_bijective g) (fun h ↦ c h)]
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
  change A.ρ g (-∑ h : G, c h) - (-∑ h : G, c h) = Nat.card G • c g
  rw [map_neg, map_sum, neg_sub_neg, hs, add_sub_cancel_left]

/-- The cocycles form a submodule of a finite product of finitely generated
abelian groups. Their quotient is finitely generated and torsion. -/
theorem unitary_lattice_h1_finite [Module.Finite ℤ A] : Finite (H1 A) := by
  haveI : IsNoetherian ℤ A := isNoetherian_of_isNoetherianRing_of_finite _ _
  haveI : IsNoetherian ℤ (G → A) := isNoetherian_pi'
  let i : oneCocycles A →+ (G → A) := AddMonoidHom.mk' Subtype.val (fun _ _ ↦ rfl)
  haveI : Module.Finite ℤ (oneCocycles A) :=
    Module.Finite.of_injective i.toIntLinearMap Subtype.val_injective
  let p : oneCocycles A →+ H1 A := AddMonoidHom.mk' (H1π A) (map_add (H1π A).hom)
  haveI : Module.Finite ℤ (H1 A) := Module.Finite.of_surjective p.toIntLinearMap
    ((ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance)
  apply Module.finite_of_fg_torsion
  rw [← AddMonoid.isTorsion_iff_isTorsion_int]
  intro x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Nat.card G, Nat.card_pos,
    unitary_lattice_h1_killed A x⟩

/-- First cohomology vanishes for an integral permutation lattice. The
coordinates of the coboundary witness are chosen orbit by orbit. -/
theorem unitary_permutation_h1 {Ω : Type} [Finite Ω] [MulAction G Ω]
    (e : A ≃ₗ[ℤ] (Ω → ℤ)) (he : ∀ g m i, e (A.ρ g m) i = e m (g⁻¹ • i)) :
    Subsingleton (H1 A) := by
  suffices hz : ∀ x : H1 A, x = 0 from ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance x
  apply (H1π_eq_zero_iff c).mpr
  have hc := (mem_oneCocycles_iff _).mp c.property
  have hk : H1π A (Nat.card G • c) = 0 :=
    (map_nsmul (H1π A).hom _ _).trans (unitary_lattice_h1_killed A (H1π A c))
  obtain ⟨m, hm⟩ := (H1π_eq_zero_iff _).mp hk
  have hfix (g : G) (i : Ω) (hi : g • i = i) : e (c g) i = 0 := by
    have h := congrArg (fun f : G → A ↦ e (f g) i) hm
    change e (A.ρ g m - m) i = e (Nat.card G • c g) i at h
    rw [map_sub, Pi.sub_apply, he, (inv_smul_eq_iff.mpr hi.symm), sub_self,
      map_nsmul, Pi.smul_apply] at h
    exact nsmul_right_injective (Nat.card_pos (α := G)).ne'
      (h.symm.trans (nsmul_zero (Nat.card G)))
  let q := Quotient.mk (MulAction.orbitRel G Ω)
  have ht (i : Ω) : ∃ t : G, t • (q i).out = i :=
    Quotient.exact (Quotient.out_eq (q i)).symm
  choose t ht using ht
  refine ⟨e.symm (fun i ↦ -e (c (t i)) i), ?_⟩
  funext g
  apply e.injective
  funext i
  rw [dZero_apply, map_sub, Pi.sub_apply, he, e.apply_symm_apply]
  let j := g⁻¹ • i
  have hq : q j = q i := Quotient.sound ⟨g⁻¹, rfl⟩
  have hgj : (g * t j) • (q i).out = i := by
    rw [mul_smul, ← hq, ht, smul_inv_smul]
  have hs : (g * t j * (t i)⁻¹) • i = i := by
    rw [mul_smul, (inv_smul_eq_iff.mpr (ht i).symm), hgj]
  have h := hc (g * t j * (t i)⁻¹) (t i)
  rw [inv_mul_cancel_right, hc g] at h
  have h' := congrArg (fun a : A ↦ e a i) h
  dsimp only at h'
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, he, he,
    (inv_smul_eq_iff.mpr hs.symm)] at h'
  have hzero := hfix _ _ hs
  change e (c (t j)) j + e (c g) i = e (c (t i)) i + e (c (g * t j * (t i)⁻¹)) i at h'
  rw [hzero, add_zero] at h'
  change -e (c (t j)) j - (-e (c (t i)) i) = e (c g) i
  rw [← h']
  abel

end Manin
