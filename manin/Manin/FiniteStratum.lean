import Manin.ProperPoint
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! §6.2. Finiteness of the residue points of any finite type scheme
over the integer ring, with the scalar map fixed. -/

namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

variable {O k : Type u} [CommRing O] [Field k] [Finite k]

/-- On an affine chart a scalar point is determined by its values on
a finite set of algebra generators. -/
theorem finite_scalarPoint_affine {R : CommRingCat.{u}} (p : Spec R ⟶ Spec (.of O))
    [LocallyOfFiniteType p] (f : O →+* k) : Finite (ScalarPoint p f) := by
  let φ := Spec.preimage p
  have hp : LocallyOfFiniteType (Spec.map φ) := by
    unfold φ
    rw [Spec.map_preimage]
    infer_instance
  have hφ : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp hp
  letI := φ.hom.toAlgebra
  have hft : Algebra.FiniteType O R := hφ
  obtain ⟨s, hs⟩ := hft.out
  let F := fun x : ScalarPoint p f => (Spec.preimage x.val).hom
  have hF (x : ScalarPoint p f) (a : O) : F x (algebraMap O R a) = f a := by
    have h := congrArg Spec.preimage x.property
    rw [Spec.preimage_comp, Spec.preimage_map] at h
    exact congrArg (fun q : CommRingCat.of O ⟶ CommRingCat.of k => q.hom a) h
  refine Finite.of_injective (fun (x : ScalarPoint p f) (a : s) => F x a.val) ?_
  intro x y he
  have eq (a : R) : F x a = F y a := by
    have ha : a ∈ Algebra.adjoin O (s : Set R) := by rw [hs]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a h => exact congrFun he ⟨a, h⟩
    | algebraMap b => rw [hF, hF]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  have e : Spec.preimage x.val = Spec.preimage y.val := by
    ext a
    exact eq a
  exact Subtype.ext (by rw [← Spec.map_preimage x.val, e, Spec.map_preimage])

/-- Every field point factors through one member of a finite affine subcover. -/
theorem finite_scalarPoint {X : Scheme.{u}} (p : X ⟶ Spec (.of O))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : O →+* k) :
    Finite (ScalarPoint p f) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let 𝒰 := X.affineCover.finiteSubcover
  haveI (i : 𝒰.J) : Finite (ScalarPoint (𝒰.map i ≫ p) f) :=
    finite_scalarPoint_affine (𝒰.map i ≫ p) f
  let F : (Σ i : 𝒰.J, ScalarPoint (𝒰.map i ≫ p) f) → ScalarPoint p f :=
    fun z => ⟨z.2.val ≫ 𝒰.map z.1, by rw [Category.assoc, z.2.property]⟩
  refine Finite.of_surjective F fun x => ?_
  let z := (⊥ : PrimeSpectrum k)
  let i := 𝒰.f (x.val.base z)
  have hr : Set.range x.val.base ⊆ Set.range (𝒰.map i).base := by
    rintro _ ⟨y, rfl⟩
    have hy : y = z := Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [hy]
    exact 𝒰.covers (x.val.base z)
  let y := IsOpenImmersion.lift (𝒰.map i) x.val hr
  have hy : y ≫ 𝒰.map i = x.val := IsOpenImmersion.lift_fac _ _ _
  have hc : y ≫ 𝒰.map i ≫ p = Spec.map (CommRingCat.ofHom f) := by
    rw [← Category.assoc, hy, x.property]
  exact ⟨⟨i, y, hc⟩, Subtype.ext hy⟩

end Manin
