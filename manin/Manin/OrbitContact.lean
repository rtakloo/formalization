import Manin.SchemeContact
import Manin.ScalarComplement

/-! Lemma 6.2. A first contact with a boundary stratum away from
the other components has generic point in the open orbit. -/

namespace Manin

open AlgebraicGeometry CategoryTheory IsLocalRing

universe v

variable {O T : Type v} [CommRing O] [CommRing T] {X U D G W : Scheme.{v}}

noncomputable def scalarPointMap (p : X ⟶ Spec (.of O)) (i : D ⟶ X) (f : O →+* T)
    (y : ScalarPoint (i ≫ p) f) : ScalarPoint p f :=
  ⟨y.val ≫ i, by rw [Category.assoc, y.property]⟩

theorem scalar_point_map_injective (p : X ⟶ Spec (.of O)) (i : D ⟶ X) [Mono i]
    (f : O →+* T) : Function.Injective (scalarPointMap p i f) := by
  intro x y h
  exact Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))

theorem model_factors_iff_mem_scalar_range (p : X ⟶ Spec (.of O)) (i : D ⟶ X) (f : O →+* T)
    (x : ScalarPoint p f) : modelFactors i x.val ↔ x ∈ Set.range (scalarPointMap p i f) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, by rw [← Category.assoc, hy, x.property]⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩

variable [IsDomain O] [ValuationRing O] (K : Type v) [Field K] [Algebra O K]
    [IsFractionRing O K] (p : X ⟶ Spec (.of O)) [IsProper p]

/-- Properness gives the integral lift in the source. Uniqueness in the target
identifies its composite with the chosen lift there, before any reduction. -/
theorem proper_reduction_map (i : D ⟶ X) [IsProper (i ≫ p)] (f : O →+* T)
    (y : ScalarPoint (i ≫ p) (algebraMap O K)) :
    properReduction K p f (scalarPointMap p i (algebraMap O K) y) =
      scalarPointMap p i f (properReduction K (i ≫ p) f y) := by
  let z := (properSectionEquiv K (i ≫ p)).symm y
  let t : IntegralSection p := ⟨z.val ≫ i, by rw [Category.assoc, z.property]⟩
  have hz : sectionPoint (algebraMap O K) z = y := proper_section_restrict K (i ≫ p) y
  have ht : (properSectionEquiv K p).symm (scalarPointMap p i (algebraMap O K) y) = t := by
    apply (properSectionEquiv K p).injective
    rw [Equiv.apply_symm_apply]
    refine (congrArg (scalarPointMap p i (algebraMap O K)) hz.symm).trans ?_
    exact Subtype.ext (Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap O K))) z.val i)
  unfold properReduction
  rw [ht]
  exact Subtype.ext (Category.assoc (Spec.map (CommRingCat.ofHom f)) z.val i).symm

theorem model_factors_proper_reduction (i : D ⟶ X) [IsProper (i ≫ p)] (f : O →+* T)
    {x : ScalarPoint p (algebraMap O K)} (hx : modelFactors i x.val) :
    modelFactors i (properReduction K p f x).val := by
  obtain ⟨y, rfl⟩ := (model_factors_iff_mem_scalar_range p i _ x).mp hx
  rw [proper_reduction_map]
  exact ⟨(properReduction K (i ≫ p) f y).val, rfl⟩

variable [IsLocalRing O] (u : U ⟶ X) (i : D ⟶ X) [SurjectiveOnStalks i] [IsProper (i ≫ p)]
    (j : G ⟶ X) [IsOpenImmersion j] (w : W ⟶ X) [SurjectiveOnStalks w] [IsProper (w ≫ p)]

/-- The second reduction rules out the designated component, and the first
reduction rules out all remaining boundary components. -/
theorem scheme_contact_subset_range
    (hcover : ∀ z : X, z ∈ Set.range j.base ∨ z ∈ Set.range i.base ∨ z ∈ Set.range w.base)
    (hdisj : Disjoint (Set.range u.base) (Set.range w.base)) :
    schemeContact K p u i ⊆ Set.range (scalarPointMap p j (algebraMap O K)) := by
  intro x hx
  rcases hcover (x.val.base (closedPoint K)) with hj | hi | hw
  · exact (model_factors_iff_mem_scalar_range p j _ x).mp
      ((field_point_factor_iff j x.val).mpr hj)
  · exact (hx.2 (model_factors_proper_reduction K p i
      (Ideal.Quotient.mk (maximalIdeal O ^ 2)) (x := x)
      ((field_point_factor_iff i x.val).mpr hi))).elim
  · obtain ⟨a, ha⟩ := hx.1
    obtain ⟨b, hb⟩ := model_factors_proper_reduction K p w (residue O) (x := x)
      ((field_point_factor_iff w x.val).mpr hw)
    let z := closedPoint (IsLocalRing.ResidueField O)
    have he : u.base (a.base z) = w.base (b.base z) :=
      congrArg (fun t : Spec (.of (IsLocalRing.ResidueField O)) ⟶ X => t.base z) (ha.trans hb.symm)
    exact (Set.disjoint_left.mp hdisj ⟨a.base z, he⟩ ⟨b.base z, rfl⟩).elim

theorem scheme_contact_image_preimage
    (hcover : ∀ z : X, z ∈ Set.range j.base ∨ z ∈ Set.range i.base ∨ z ∈ Set.range w.base)
    (hdisj : Disjoint (Set.range u.base) (Set.range w.base)) :
    scalarPointMap p j (algebraMap O K) ''
      (scalarPointMap p j (algebraMap O K) ⁻¹' schemeContact K p u i) = schemeContact K p u i :=
  Set.image_preimage_eq_of_subset (scheme_contact_subset_range K p u i j w hcover hdisj)

end Manin
