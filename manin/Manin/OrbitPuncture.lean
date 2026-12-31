import Manin.OrbitContact
import Manin.ModelReduction
import Manin.DivisorChart

/-! §6.3. Over a fixed residue point of the stratum the complement
of the open orbit is cut out by the local divisor equation. -/

namespace Manin

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe v

variable {O : Type v} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K]
    {X U D G W : Scheme.{v}} (p : X ⟶ Spec (.of O)) [IsProper p]
    (u : U ⟶ X) (i : D ⟶ X) [SurjectiveOnStalks i]
    (j : G ⟶ X) [IsOpenImmersion j] (w : W ⟶ X) [SurjectiveOnStalks w] [IsProper (w ≫ p)]
    (hcover : ∀ z : X, z ∈ Set.range j.base ∨ z ∈ Set.range i.base ∨ z ∈ Set.range w.base)
    (hdisj : Disjoint (Set.range u.base) (Set.range w.base))
    (hji : Disjoint (Set.range j.base) (Set.range i.base))

include hcover hdisj hji

/-- The first reduction excludes the other components, leaving just the
question of factorization of the generic point through the chosen divisor. -/
theorem orbit_iff_not_model_factors (x : ScalarPoint p (algebraMap O K))
    (hfirst : modelFactors u (properReduction K p (residue O) x).val) :
    x ∈ Set.range (scalarPointMap p j (algebraMap O K)) ↔ ¬ modelFactors i x.val := by
  rw [← model_factors_iff_mem_scalar_range]
  constructor
  · intro hj hi
    exact Set.disjoint_left.mp hji ((field_point_factor_iff j x.val).mp hj)
      ((field_point_factor_iff i x.val).mp hi)
  · intro hi
    rcases hcover (x.val.base (closedPoint K)) with hj | hd | hw
    · exact (field_point_factor_iff j x.val).mpr hj
    · exact (hi ((field_point_factor_iff i x.val).mpr hd)).elim
    · obtain ⟨a, ha⟩ := hfirst
      obtain ⟨b, hb⟩ := model_factors_proper_reduction K p w (residue O) (x := x)
        ((field_point_factor_iff w x.val).mpr hw)
      let z := closedPoint (IsLocalRing.ResidueField O)
      have he : u.base (a.base z) = w.base (b.base z) :=
        congrArg (fun t : Spec (.of (IsLocalRing.ResidueField O)) ⟶ X => t.base z)
          (ha.trans hb.symm)
      exact (Set.disjoint_left.mp hdisj ⟨a.base z, he⟩ ⟨b.base z, rfl⟩).elim

variable {A : Type v} [CommRing A] {c : Spec (.of A) ⟶ X}

/-- The affine test uses nonvanishing in the valuation ring, including
points of arbitrary positive finite order of contact. -/
theorem orbit_puncture {a : A} {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m c i)
    (s : A →+* O) (x : ScalarPoint p (algebraMap O K))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp s)) ≫ c)
    (hfirst : modelFactors u (properReduction K p (residue O) x).val) :
    x ∈ Set.range (scalarPointMap p j (algebraMap O K)) ↔ s a ≠ 0 := by
  rw [orbit_iff_not_model_factors K p u i j w hcover hdisj hji x hfirst, hx]
  apply not_congr
  refine (divisor_chart_iff hd ((algebraMap O K).comp s)).trans ?_
  rw [RingHom.comp_apply]
  exact ⟨fun h => IsFractionRing.injective O K (h.trans (map_zero (algebraMap O K)).symm),
    fun h => by rw [h, map_zero]⟩

/-- A chart above a single point of the stratum gives the first
reduction hypothesis simultaneously for every integral lift. -/
theorem orbit_puncture_in_chart {ι : Type v} [Algebra (MvPolynomial ι O) A]
    (hc : c ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι O) A).comp C)))
    {g : A →+* O ⧸ maximalIdeal O}
    (hg : modelFactors u (Spec.map (CommRingCat.ofHom g) ≫ c))
    {a : A} {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m c i)
    (t : EtalePoint ι g) (x : ScalarPoint p (algebraMap O K))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp t.hom)) ≫ c) :
    x ∈ Set.range (scalarPointMap p j (algebraMap O K)) ↔ t.hom a ≠ 0 := by
  apply orbit_puncture K p u i j w hcover hdisj hji hd t.hom x hx
  have hr : (residue O).comp t.hom = g := RingHom.ext t.reduction
  rw [proper_reduction_chart c hc (residue O) t x hx, hr]
  exact hg

end Manin
