import Manin.SchemeContact
import Manin.DivisorChart
import Manin.ModelReduction
import Manin.GenericFiber

/-! Lemma 6.2. Read scheme-theoretic first contact on each fiber
by the second coordinate reduction. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
universe v₇
variable {O K : Type v₇} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]
    {X U D : Scheme.{v₇}} {p : X ⟶ Spec (.of O)} [IsProper p]

theorem generic_fiber_disjoint {a b : Spec (.of (ResidueField O)) ⟶ X} (h : a ≠ b) :
    Disjoint (genericFiber K p a) (genericFiber K p b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : (properReduction K p (residue O) x).val = a := hx
  have hy' : (properReduction K p (residue O) x).val = b := hy
  exact h (hx'.symm.trans hy')

variable {A ι : Type v₇} [CommRing A] [Algebra (MvPolynomial ι O) A]

theorem scheme_contact_in_chart {j : Spec (.of A) ⟶ X}
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι O) A).comp C)))
    {g : A →+* O ⧸ maximalIdeal O} {u : U ⟶ X} {i : D ⟶ X}
    (hg : modelFactors u (Spec.map (CommRingCat.ofHom g) ≫ j))
    {a : A} {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m j i)
    (t : EtalePoint ι g) (x : ScalarPoint p (algebraMap O K))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp t.hom)) ≫ j) :
    x ∈ schemeContact K p u i ↔
      Ideal.Quotient.mk (maximalIdeal O ^ 2) (t.hom a) ≠ 0 := by
  have hr : (residue O).comp t.hom = g := RingHom.ext t.reduction
  change (modelFactors u _ ∧ ¬ modelFactors i _) ↔ _
  rw [proper_reduction_chart j hj (residue O) t x hx,hr,and_iff_right hg,
    proper_reduction_chart j hj _ t x hx]
  exact not_congr (divisor_chart_iff hd _)

end Manin
