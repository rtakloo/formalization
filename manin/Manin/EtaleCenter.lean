import Manin.EtaleCoordinates

/-! Lemma 6.2. Lift each residue coordinate separately. Coordinates
which vanish at the point, in particular a boundary equation, are
left unchanged. -/
namespace Manin
open MvPolynomial

variable {O A ι : Type*} [CommRing O] [CommRing A] [Algebra (MvPolynomial ι O) A]
    {I : Ideal O}

theorem etale_center_exists (g : A →+* O ⧸ I)
    (hg : ∀ r : O, g (algebraMap (MvPolynomial ι O) A (C r)) = Ideal.Quotient.mk I r) :
    ∃ b : ι → O, (∀ i, g (algebraMap (MvPolynomial ι O) A (X i)) = 0 → b i = 0) ∧
      ∀ P : MvPolynomial ι O, g (algebraMap (MvPolynomial ι O) A P) =
        Ideal.Quotient.mk I (eval b P) := by
  classical
  let z (i : ι) := g (algebraMap (MvPolynomial ι O) A (X i))
  choose c hc using fun i => Ideal.Quotient.mk_surjective (z i)
  let b (i : ι) := if z i = 0 then 0 else c i
  have hb (i : ι) : Ideal.Quotient.mk I (b i) = z i := by
    by_cases h : z i = 0
    · simp [b,h]
    · simpa only [b,if_neg h] using hc i
  refine ⟨b,fun i hi => if_pos hi,?_⟩
  have h : g.comp (algebraMap (MvPolynomial ι O) A) =
      (Ideal.Quotient.mk I).comp (eval b) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,RingHom.comp_apply,eval_C,hg]
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,eval_X,hb]
  exact fun P => DFunLike.congr_fun h P

end Manin
