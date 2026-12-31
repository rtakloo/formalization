import Manin.ProperPoint
import Manin.PlaceCompact

/-! Lemma 6.2. Reduction of points of the generic fiber of a proper
model at a finite place uses the unique integral extension. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing
open scoped NumberField
universe w₁
variable {F : Type w₁} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {X : Scheme.{w₁}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]

noncomputable def placeSectionEquiv :
    IntegralSection p ≃ ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) :=
  properSectionEquiv (v.adicCompletion F) p

noncomputable def placeModelReduction (n : ℕ)
    (x : ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))) :
    ScalarPoint p (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ n)) :=
  sectionPoint _ ((placeSectionEquiv v p).symm x)

theorem place_model_reduction_section (n : ℕ) (s : IntegralSection p) :
    placeModelReduction v p n (sectionPoint (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) s) =
      sectionPoint (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ n)) s :=
  congrArg (sectionPoint _) ((placeSectionEquiv v p).symm_apply_apply s)

end Manin
