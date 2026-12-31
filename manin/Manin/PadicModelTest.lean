import Manin.PadicFiber
import Manin.OrbitPuncture
import Manin.SchemeFiber
import Manin.PadicOrder

/-! On the same split chart the two model conditions mean precisely
nonzero normal coordinate and order one, respectively. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Set

variable {p d : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra (PadicChartRing p d) A]
    {g : A →+* ℤ_[p] ⧸ maximalIdeal ℤ_[p]} {b : Fin (d - 1) → ℤ_[p]}
    {y : PadicTangents p d} {z : ℤ_[p]} (t : EtalePoint (Option (Fin (d - 1))) g)
    (he : ∀ P, t.hom (algebraMap (PadicChartRing p d) A P) = padicTranslatedEval P b y z)

include he in
theorem padic_model_normal :
    t.hom (algebraMap (PadicChartRing p d) A (MvPolynomial.X none)) = z := by
  rw [he,padicTranslatedEval,eval_X]
  rfl

theorem padic_model_order (z : ℤ_[p]) (hz : PadicInt.toZMod z = 0) :
    Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ 2) z ≠ 0 ↔ z ∈ padicOrderOne p := by
  rw [padicOrderOne_iff, and_iff_right ((padic_zero_iff_dvd z).mp hz), ne_eq,
    Ideal.Quotient.eq_zero_iff_mem,PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]

variable {X U D G W : Scheme.{0}} {s : X ⟶ Spec (.of ℤ_[p])} [IsProper s]
    {u : U ⟶ X} {i : D ⟶ X} {c : Spec (.of A) ⟶ X}
    (hc : c ≫ s = Spec.map (CommRingCat.ofHom ((algebraMap (PadicChartRing p d) A).comp C)))
    (hg : modelFactors u (Spec.map (CommRingCat.ofHom g) ≫ c))
variable {m : Spec (.of (A ⧸ Ideal.span {(algebraMap (PadicChartRing p d) A (MvPolynomial.X none))})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(algebraMap (PadicChartRing p d) A (MvPolynomial.X none))})))) m c i)
    (x : ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap ℤ_[p] ℚ_[p]).comp t.hom)) ≫ c)

include hc hg hd he hx in
theorem padic_scheme_order (hz : PadicInt.toZMod z = 0) :
    x ∈ schemeContact ℚ_[p] s u i ↔ z ∈ padicOrderOne p := by
  rw [scheme_contact_in_chart hc hg hd t x hx,padic_model_normal t he,padic_model_order z hz]

include hc hg hd he hx in
theorem padic_scheme_orbit [SurjectiveOnStalks i]
    (j : G ⟶ X) [IsOpenImmersion j] (w : W ⟶ X) [SurjectiveOnStalks w] [IsProper (w ≫ s)]
    (hcover : ∀ a : X, a ∈ range j.base ∨ a ∈ range i.base ∨ a ∈ range w.base)
    (hdisj : Disjoint (range u.base) (range w.base))
    (hji : Disjoint (range j.base) (range i.base)) :
    x ∈ range (scalarPointMap s j (algebraMap ℤ_[p] ℚ_[p])) ↔ z ≠ 0 := by
  rw [orbit_puncture_in_chart ℚ_[p] s u i j w hcover hdisj hji hc hg hd t x hx,padic_model_normal t he]

end Manin
