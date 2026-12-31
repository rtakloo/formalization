import Manin.EtaleFiber
import Mathlib.Algebra.MvPolynomial.Eval

/-! Lemma 6.2. Affine formal étale coordinates at any residue point.
A chosen identification of the residue field allows either the abstract
residue field or a concrete finite ring. -/
namespace Manin
universe w
variable {O A k ι : Type w} [CommRing O] [CommRing A] [CommRing k]
    [Algebra (MvPolynomial ι O) A] [Algebra.FormallyEtale (MvPolynomial ι O) A]
    {I : Ideal O} [IsAdicComplete I O]

theorem etale_coordinates (e : (O ⧸ I) ≃+* k) (g : A →+* k) (b : ι → O)
    (hg : ∀ P : MvPolynomial ι O,
      g (algebraMap (MvPolynomial ι O) A P) =
        e (Ideal.Quotient.mk I (MvPolynomial.eval b P)))
    (x : ι → O) (hx : ∀ j, x j - b j ∈ I) :
    ∃! f : A →+* O, (∀ a, e (Ideal.Quotient.mk I (f a)) = g a) ∧
      ∀ P : MvPolynomial ι O, f (algebraMap (MvPolynomial ι O) A P) =
        MvPolynomial.eval x P := by
  have he : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ b := by
    funext j
    exact Ideal.Quotient.eq.mpr (hx j)
  have h (P : MvPolynomial ι O) :
      (e.symm.toRingHom.comp g) (algebraMap (MvPolynomial ι O) A P) =
        Ideal.Quotient.mk I (MvPolynomial.eval x P) := by
    change e.symm (g _) = _
    rw [hg, e.symm_apply_apply, MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp, he]
  refine (existsUnique_congr (p := fun f : A →+* O =>
    (∀ a, Ideal.Quotient.mk I (f a) = (e.symm.toRingHom.comp g) a) ∧
    ∀ P, f (algebraMap (MvPolynomial ι O) A P) = MvPolynomial.eval x P) ?_).mp
      (formally_etale_residue_lift (I := I) (e.symm.toRingHom.comp g) (MvPolynomial.eval x) h)
  intro f
  apply and_congr_left'
  apply forall_congr'
  intro a
  change (Ideal.Quotient.mk I (f a) = e.symm (g a)) ↔ _
  rw [← e.injective.eq_iff, e.apply_symm_apply]

end Manin
