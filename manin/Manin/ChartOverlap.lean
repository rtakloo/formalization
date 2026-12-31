import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! §6.2. Near a common field point of two affine charts, a principal
open in the first admits a transition morphism into the second. -/

namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

theorem chart_overlap {A B k : Type u} [CommRing A] [CommRing B] [Field k]
    {X : Scheme.{u}} (f : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    {g : A →+* k} {h : B →+* k}
    (he : Spec.map (CommRingCat.ofHom g) ≫ f = Spec.map (CommRingCat.ofHom h) ≫ j) :
    ∃ s : A, g s ≠ 0 ∧ ∃ φ : B →+* Localization.Away s,
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ f =
        Spec.map (CommRingCat.ofHom φ) ≫ j := by
  let x : PrimeSpectrum A := PrimeSpectrum.comap g (⊥ : PrimeSpectrum k)
  let V : Set (PrimeSpectrum A) := f.base ⁻¹' Set.range j.base
  have ho : IsOpen V := (IsOpenImmersion.isOpen_range j).preimage f.base.hom.2
  have hx : x ∈ V := by
    refine ⟨(Spec.map (CommRingCat.ofHom h)).base (⊥ : PrimeSpectrum k), ?_⟩
    change (Spec.map (CommRingCat.ofHom h) ≫ j).base (⊥ : PrimeSpectrum k) =
      (Spec.map (CommRingCat.ofHom g) ≫ f).base (⊥ : PrimeSpectrum k)
    rw [he]
  obtain ⟨_, ⟨s,rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
  have hgs : g s ≠ 0 := by
    intro hz
    apply hs
    change g s ∈ (⊥ : PrimeSpectrum k).asIdeal
    rw [hz]
    exact Ideal.zero_mem _
  let i := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))
  have hr : Set.range (i ≫ f).base ⊆ Set.range j.base := by
    rintro _ ⟨y, rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).le ⟨y, rfl⟩
  let t := IsOpenImmersion.lift j (i ≫ f) hr
  refine ⟨s, hgs, (Spec.preimage t).hom, ?_⟩
  change i ≫ f = Spec.map (Spec.preimage t) ≫ j
  rw [Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac j (i ≫ f) hr).symm

end Manin
