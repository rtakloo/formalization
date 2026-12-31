import Mathlib.AlgebraicGeometry.OpenImmersion

/-! §6.2. A point over a local ring belongs to an open chart as soon
as its closed point belongs to that chart. -/

namespace Manin

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

variable {O : Type u} [CommRing O] [IsLocalRing O] {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (x : Spec (CommRingCat.of O) ⟶ X)

/-- An open neighborhood of the closed point contains its generalizations. -/
theorem local_factor_of_closedPoint (h : x.base (closedPoint O) ∈ Set.range j.base) :
    ∃! y : Spec (CommRingCat.of O) ⟶ U, y ≫ j = x := by
  have hr : Set.range x.base ⊆ Set.range j.base := by
    rintro _ ⟨a, rfl⟩
    exact ((specializes_closedPoint a).map x.base.hom.2).mem_open
      (IsOpenImmersion.isOpen_range j) h
  exact ⟨IsOpenImmersion.lift j x hr, IsOpenImmersion.lift_fac j x hr,
    IsOpenImmersion.lift_uniq j x hr⟩

/-- A prescribed factorization over the residue field is recovered exactly
by reducing the unique lift through the open immersion. -/
theorem local_factor_of_residue (a : Spec (CommRingCat.of (ResidueField O)) ⟶ U)
    (ha : a ≫ j = Spec.map (CommRingCat.ofHom (residue O)) ≫ x) :
    ∃! y : Spec (CommRingCat.of O) ⟶ U, y ≫ j = x ∧
      Spec.map (CommRingCat.ofHom (residue O)) ≫ y = a := by
  have h : x.base (closedPoint O) ∈ Set.range j.base := by
    let z := closedPoint (ResidueField O)
    refine ⟨a.base z, ?_⟩
    have hz : (Spec.map (CommRingCat.ofHom (residue O))).base z = closedPoint O :=
      IsLocalRing.PrimeSpectrum.comap_residue O z
    rw [← Scheme.comp_base_apply, ha, Scheme.comp_base_apply, hz]
  obtain ⟨y, hy, hu⟩ := local_factor_of_closedPoint j x h
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hu z hz.1⟩
  rw [← cancel_mono j, Category.assoc, hy, ha]

end Manin
