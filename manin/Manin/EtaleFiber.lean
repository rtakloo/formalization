import Manin.EtaleSeparated
import Manin.EtaleLift
import Mathlib.RingTheory.Etale.Basic

/-! Lemmas 6.2 and 6.3. Fix the residue point of an affine étale
chart. Every lift of its coordinates gives exactly one local point. -/
namespace Manin
universe v
variable {R A O : Type v} [CommRing R] [CommRing A] [CommRing O] [Algebra R A]
    {I : Ideal O}

theorem formally_etale_residue_lift [Algebra.FormallyEtale R A] [IsAdicComplete I O]
    (g : A →+* O ⧸ I) (φ : R →+* O)
    (h : ∀ x : R, g (algebraMap R A x) = Ideal.Quotient.mk I (φ x)) :
    ∃! f : A →+* O, (∀ a, Ideal.Quotient.mk I (f a) = g a) ∧
      ∀ x : R, f (algebraMap R A x) = φ x := by
  letI : Algebra R O := φ.toAlgebra
  let G : A →ₐ[R] O ⧸ I := { g with commutes' := h }
  obtain ⟨F,hF⟩ := formally_smooth_adic_lift I G
  have hr (a : A) : Ideal.Quotient.mk I (F a) = g a := AlgHom.congr_fun hF a
  refine ⟨F.toRingHom,⟨hr,fun x => F.commutes x⟩,?_⟩
  intro f hf
  exact unramified_fiber_injective (I := I)
    (fun a => Ideal.Quotient.eq.mp ((hf.1 a).trans (hr a).symm))
    (fun x => (hf.2 x).trans (F.commutes x).symm)

end Manin
