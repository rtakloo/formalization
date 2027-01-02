import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RepresentationTheory.GroupCohomology.LowDegree
import Mathlib.Topology.Order

/-! §20, Characters (v1 lines 5755–5762). A continuous cocycle with values in
a finite discrete module and the finite action quotient have a common finite
quotient. The image of the pair in a semidirect product gives this quotient
even when the cocycle takes nonzero values on the kernel of the action.

The construction transports local coboundaries to the images of decomposition
groups. The Galois action, local pairing, Chebotarev coverage and cyclicity
of the archimedean images are separate inputs. -/

namespace Manin

open groupCohomology

universe u v

variable {Γ H : Type*} {G : Type u} {M : Type v} [Group Γ] [Group G] [Group H] [AddCommGroup M]
  [DistribMulAction G M] {q : Γ →* G} {c : Γ → M}

/-- A coboundary witness on a subgroup works on its image and conversely
whenever the action and cocycle factor through the same homomorphism. -/
theorem unitary_cocycle_local_coboundary_iff {π : Γ →* H} {p : H →* G} {d : H → M}
    (hp : p.comp π = q) (hd : ∀ x, d (π x) = c x) (D : Subgroup Γ) (m : M) :
    (∀ x ∈ D, q x • m - m = c x) ↔ ∀ y ∈ D.map π, p y • m - m = d y := by
  have hq (x : Γ) : p (π x) = q x := DFunLike.congr_fun hp x
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    rw [hq, hd]
    exact h x hx
  · intro h x hx
    rw [← hq, ← hd]
    exact h (π x) ⟨x, hx, rfl⟩

variable [TopologicalSpace Γ] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- The joint image of the cocycle and the action quotient is a finite
discrete quotient with a cocycle for the induced action. Finiteness of the
two targets suffices, so compactness of the source is unnecessary. -/
theorem unitary_finite_cocycle_quotient (hq : Continuous q) (hc : Continuous c)
    (h : ∀ x y, c (x * y) = q x • c y + c x) :
    ∃ (K : Type (max u v)) (_ : Group K) (_ : Finite K) (_ : TopologicalSpace K)
      (_ : DiscreteTopology K) (π : Γ →* K) (p : K →* G) (d : K → M),
      Continuous π ∧ Function.Surjective π ∧ p.comp π = q ∧ (∀ x, d (π x) = c x) ∧
      (letI := DistribMulAction.compHom M p; IsOneCocycle d) ∧
      ∀ D : Subgroup Γ, (∃ m : M, ∀ x ∈ D, q x • m - m = c x) ↔
        ∃ m : M, ∀ y ∈ D.map π, p y • m - m = d y := by
  let φ : G →* MulAut (Multiplicative M) :=
    { toFun := fun g ↦ AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv M g)
      map_one' := MulEquiv.ext fun a ↦ congrArg Multiplicative.ofAdd (one_smul G a.toAdd)
      map_mul' := fun g k ↦ MulEquiv.ext fun a ↦
        congrArg Multiplicative.ofAdd (mul_smul g k a.toAdd) }
  let F : Γ →* Multiplicative M ⋊[φ] G :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd (c x), q x⟩
      map_one' := by
        have h₁ : c 1 = 0 := by simpa using h 1 1
        exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd h₁) (map_one q)
      map_mul' := fun x y ↦ SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd ((h x y).trans (add_comm _ _))) (map_mul q x y) }
  letI : Finite F.range := Finite.of_injective
    (fun y : F.range ↦ SemidirectProduct.equivProd y.val)
    (SemidirectProduct.equivProd.injective.comp Subtype.val_injective)
  letI : TopologicalSpace F.range := ⊥
  letI : DiscreteTopology F.range := discreteTopology_bot _
  let p := SemidirectProduct.rightHom.comp F.range.subtype
  let d := fun y : F.range ↦ y.val.left.toAdd
  have hp : p.comp F.rangeRestrict = q := rfl
  have hd : ∀ x, d (F.rangeRestrict x) = c x := fun _ ↦ rfl
  refine ⟨F.range, inferInstance, inferInstance, inferInstance, inferInstance,
    F.rangeRestrict, p, d, ?_, F.rangeRestrict_surjective, hp, hd, ?_, fun D ↦
      exists_congr (unitary_cocycle_local_coboundary_iff hp hd D)⟩
  · apply continuous_discrete_rng.mpr
    intro y
    have he : F.rangeRestrict ⁻¹' {y} = c ⁻¹' {d y} ∩ q ⁻¹' {p y} := by
      ext x
      constructor
      · intro hx
        change F.rangeRestrict x = y at hx
        exact ⟨congrArg d hx, congrArg p hx⟩
      · rintro ⟨hx, hqx⟩
        exact Subtype.ext (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hx) hqx)
    rw [he]
    exact (continuous_discrete_rng.mp hc _).inter (continuous_discrete_rng.mp hq _)
  · intro y z
    change d y + p y • d z = p y • d z + d y
    exact add_comm _ _

end Manin
