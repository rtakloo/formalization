import Manin.EtalePoint
import Mathlib.Topology.LocallyConstant.Basic

/-! Lemma 6.2. Agreement of the coordinates through one precision
determines the full reduction on the residue fiber. -/

namespace Manin

open MvPolynomial Filter

universe v₃
variable {O A ι : Type v₃} [CommRing O] [CommRing A]
    [Algebra (MvPolynomial ι O) A] [Algebra.FormallyUnramified (MvPolynomial ι O) A]
    {I : Ideal O} {g : A →+* O ⧸ I} {n : ℕ}

/-- The criterion holds for arbitrary index sets of chart coordinates. -/
theorem etale_point_reduction_eq_iff {s t : EtalePoint ι g} :
    (Ideal.Quotient.mk (I ^ n)).comp s.hom = (Ideal.Quotient.mk (I ^ n)).comp t.hom ↔
      ∀ i : ι, Ideal.Quotient.mk (I ^ n) (s.hom (algebraMap (MvPolynomial ι O) A (X i))) =
        Ideal.Quotient.mk (I ^ n) (t.hom (algebraMap (MvPolynomial ι O) A (X i))) := by
  constructor
  · intro h i
    exact RingHom.congr_fun h (algebraMap (MvPolynomial ι O) A (X i))
  · intro h
    have hI (a : A) : s.hom a - t.hom a ∈ I := by
      rw [← Ideal.Quotient.eq, s.reduction, t.reduction]
    have hR (P : MvPolynomial ι O) :
        s.hom (algebraMap (MvPolynomial ι O) A P) -
          t.hom (algebraMap (MvPolynomial ι O) A P) ∈ I ^ n := by
      have he : (Ideal.Quotient.mk (I ^ n)) ∘
          (fun i => s.hom (algebraMap (MvPolynomial ι O) A (X i))) =
          (Ideal.Quotient.mk (I ^ n)) ∘
          (fun i => t.hom (algebraMap (MvPolynomial ι O) A (X i))) := funext h
      rw [← Ideal.Quotient.eq, etale_point_eval, etale_point_eval,
        MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp, he]
    exact RingHom.ext fun a => Ideal.Quotient.eq.mpr (formally_unramified_congr hI hR a)

/-- A single neighborhood suffices for every regular function on the chart. -/
theorem etale_point_reduction_locallyConstant [Finite ι] [TopologicalSpace O]
    (h : IsLocallyConstant (Ideal.Quotient.mk (I ^ n))) :
    IsLocallyConstant (fun t : EtalePoint ι g => (Ideal.Quotient.mk (I ^ n)).comp t.hom) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  simp only [etale_point_reduction_eq_iff]
  refine eventually_all.mpr fun i => ?_
  exact (h.comp_continuous (etale_point_continuous
    (algebraMap (MvPolynomial ι O) A (X i)))).eventually_eq t

end Manin
