import Manin.ModelHeight
import Manin.SchemeFiber

/-! Lemma 6.2. On a model chart with no other boundary through the
residue point, the order test implies the full height vector. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MvPolynomial
open scoped NumberField
universe w₇
variable {F : Type w₇} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {A ι : Type w₇} [CommRing A]
    [Algebra (MvPolynomial ι (v.adicCompletionIntegers F)) A]
    {X U D : Scheme.{w₇}} {p : X ⟶ Spec (.of (v.adicCompletionIntegers F))} [IsProper p]
    {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 800000 in
theorem scheme_contact_height {j : Spec (.of A) ⟶ X}
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι (v.adicCompletionIntegers F)) A).comp C)))
    {g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F)} {u : U ⟶ X} {i : D ⟶ X}
    (hg : modelFactors u (Spec.map (CommRingCat.ofHom g) ≫ j))
    (t : EtalePoint ι g) (x : ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp t.hom)) ≫ j)
    (a : J → A) (l : J) (e : J → V) (κ : V →ₗ[ℝ] ℝ)
    {m : Spec (.of (A ⧸ Ideal.span {a l})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a l})))) m j i)
    (h₁ : g (a l) = 0) (hu : ∀ k, k ≠ l → g (a k) ≠ 0)
    (hc : x ∈ schemeContact (v.adicCompletion F) p u i)
    {w : V} {H : ℝ}
    (hw : (∀ k, t.hom (a k) ≠ 0) →
      w = ∑ k, Real.log ‖(t.hom (a k) : (v.adicCompletion F))‖⁻¹ • e k)
    (hH : H = Real.exp (κ w)) :
    (∀ k, t.hom (a k) ≠ 0) ∧ w = Real.log (Ideal.absNorm v.asIdeal) • e l ∧
      H = (Ideal.absNorm v.asIdeal : ℝ) ^ κ (e l) := by
  have h₂ := (scheme_contact_in_chart hj hg hd t x hx).mp hc
  obtain ⟨hne,hv,hh⟩ := model_height v t l a e κ h₁ h₂ hu
  exact ⟨hne,(hw hne).trans hv,by rw [hH,hw hne,hh]⟩

end Manin
