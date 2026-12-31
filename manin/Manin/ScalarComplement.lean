import Manin.ProperPoint
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.SetTheory.Cardinal.Finite

/-! §§3,6. Field points split between a closed subscheme and its open
complement, even when the closed subscheme has nilpotents. -/

namespace Manin

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

variable {O k : Type u} [CommRing O] [Field k] {U Y Z : Scheme.{u}}

/-- A morphism surjective on stalks induces isomorphisms on residue fields.
This suffices for factorization of field points through its image. -/
theorem field_point_factor_iff (i : Z ⟶ Y) [SurjectiveOnStalks i] (x : Spec (.of k) ⟶ Y) :
    (∃ y : Spec (.of k) ⟶ Z, y ≫ i = x) ↔ x.base (closedPoint k) ∈ Set.range i.base := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.base (closedPoint k), rfl⟩
  rintro ⟨z, hz⟩
  have hsurj : Function.Surjective (i.residueFieldMap z).hom := by
    intro b
    obtain ⟨a, ha⟩ := Z.residue_surjective z b
    obtain ⟨c, hc⟩ := i.stalkMap_surjective z a
    refine ⟨Y.residue (i.base z) c, ?_⟩
    change (Y.residue (i.base z) ≫ i.residueFieldMap z) c = b
    rw [Scheme.residue_residueFieldMap, CommRingCat.comp_apply, hc, ha]
  let e := RingEquiv.ofBijective (i.residueFieldMap z).hom
    ⟨(i.residueFieldMap z).hom.injective, hsurj⟩
  let r := CommRingCat.ofHom e.symm.toRingHom
  have hr : i.residueFieldMap z ≫ r = 𝟙 _ := by
    ext a
    exact e.symm_apply_apply a
  obtain ⟨q, hq⟩ : ∃ q : Y.residueField (i.base z) ⟶ .of k,
      Spec.map q ≫ Y.fromSpecResidueField (i.base z) = x := by
    rw [hz]
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y x⟩
  refine ⟨Spec.map (r ≫ q) ≫ Z.fromSpecResidueField z, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.Spec_map_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, ← Category.assoc, hr, Category.id_comp, hq]

/-- Count a subscheme by the underlying images of its scalar points. -/
theorem scalar_subscheme_card (p : Y ⟶ Spec (.of O)) (f : O →+* k)
    (i : Z ⟶ Y) [IsPreimmersion i] :
    Nat.card (ScalarPoint (i ≫ p) f) =
      Nat.card {x : ScalarPoint p f // x.val.base (closedPoint k) ∈ Set.range i.base} := by
  let F : ScalarPoint (i ≫ p) f →
      {x : ScalarPoint p f // x.val.base (closedPoint k) ∈ Set.range i.base} :=
    fun y => ⟨⟨y.val ≫ i, by rw [Category.assoc, y.property]⟩, ⟨y.val.base (closedPoint k), rfl⟩⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext ((cancel_mono i).mp (congrArg (fun y => y.val.val) h))
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (field_point_factor_iff i x.val).mpr hx
    exact ⟨⟨y, by rw [← Category.assoc, hy, x.property]⟩, Subtype.ext (Subtype.ext hy)⟩

/-- Any open immersion with complementary image gives the same count. -/
theorem scalar_complement_card (p : Y ⟶ Spec (.of O)) (f : O →+* k) [Finite (ScalarPoint p f)]
    (j : U ⟶ Y) [IsOpenImmersion j] (i : Z ⟶ Y) [IsClosedImmersion i]
    (h : Set.range j.base = (Set.range i.base)ᶜ) :
    Nat.card (ScalarPoint (j ≫ p) f) + Nat.card (ScalarPoint (i ≫ p) f) =
      Nat.card (ScalarPoint p f) := by
  classical
  rw [scalar_subscheme_card, scalar_subscheme_card, h, add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl
    (fun x : ScalarPoint p f => x.val.base (closedPoint k) ∈ Set.range i.base))

/-- The canonical open complement of the closed subscheme. -/
noncomputable def scalarComplement (i : Z ⟶ Y) [IsClosedImmersion i] : Y.Opens :=
  ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem scalar_open_closed_card (p : Y ⟶ Spec (.of O)) (f : O →+* k) [Finite (ScalarPoint p f)]
    (i : Z ⟶ Y) [IsClosedImmersion i] :
    Nat.card (ScalarPoint ((scalarComplement i).ι ≫ p) f) + Nat.card (ScalarPoint (i ≫ p) f) =
      Nat.card (ScalarPoint p f) :=
  scalar_complement_card p f (scalarComplement i).ι i (scalarComplement i).range_ι

end Manin
