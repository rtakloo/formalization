import Manin.EtalePoint

/-! Lemma 6.2. Every affine formally étale residue fiber
is homeomorphic to the product of the coordinate ideals. -/
namespace Manin
open MvPolynomial
universe v₂
variable {O A ι : Type v₂} [CommRing O] [CommRing A]
    [Algebra (MvPolynomial ι O) A] [Algebra.FormallyEtale (MvPolynomial ι O) A]
    {I : Ideal O} [IsAdicComplete I O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

theorem etale_homeomorph (hI : IsClosed (I : Set O)) (g : A →+* O ⧸ I) (b : ι → O)
    (hg : ∀ P : MvPolynomial ι O, g (algebraMap (MvPolynomial ι O) A P) =
      Ideal.Quotient.mk I (eval b P)) :
    ∃ E : (ι → I) ≃ₜ EtalePoint ι g, ∀ x P,
      (E x).hom (algebraMap (MvPolynomial ι O) A P) = eval (fun i => b i + (x i).val) P := by
  have hf (x : ι → I) := (etale_coordinates (I := I) (RingEquiv.refl _) g b hg
    (fun i => b i + (x i).val) (fun i => by rw [add_sub_cancel_left]; exact (x i).property)).exists
  choose f hf' using hf
  have hr (x : ι → I) (a : A) : Ideal.Quotient.mk I (f x a) = g a := (hf' x).1 a
  have he (x : ι → I) (P : MvPolynomial ι O) :
      f x (algebraMap (MvPolynomial ι O) A P) = eval (fun i => b i + (x i).val) P := (hf' x).2 P
  let F (x : ι → I) : EtalePoint ι g :=
    ⟨f x,hr x,fun r => by rw [he,eval_C]⟩
  have hi (t : EtalePoint ι g) (i : ι) : t.hom (algebraMap (MvPolynomial ι O) A (X i)) - b i ∈ I := by
    rw [← Ideal.Quotient.eq,t.reduction,hg,eval_X]
  let L (t : EtalePoint ι g) (i : ι) : I :=
    ⟨t.hom (algebraMap (MvPolynomial ι O) A (X i)) - b i,hi t i⟩
  have hL : Function.LeftInverse L F := by
    intro x
    funext i
    apply Subtype.ext
    change f x (algebraMap (MvPolynomial ι O) A (X i)) - b i = _
    rw [he,eval_X,add_sub_cancel_left]
  have hR : Function.RightInverse L F := by
    intro t
    apply etale_point_ext
    apply unramified_fiber_injective (I := I) (R := MvPolynomial ι O)
    · intro a
      rw [← Ideal.Quotient.eq,(F (L t)).reduction,t.reduction]
    · intro P
      change f (L t) _ = _
      rw [he,etale_point_eval t]
      simp [L]
  have hcon : Continuous F := by
    apply continuous_induced_rng.mpr
    refine continuous_pi fun a => continuous_of_formally_unramified
      (R := MvPolynomial ι O) hI f ?_ ?_ a
    · intro x y b
      rw [← Ideal.Quotient.eq,hr,hr]
    · intro P
      simp only [he]
      exact (MvPolynomial.continuous_eval P).comp
        (continuous_pi fun i => continuous_const.add (continuous_subtype_val.comp (continuous_apply i)))
  have hl : Continuous L :=
    continuous_pi fun i => ((etale_point_continuous _).sub continuous_const).subtype_mk (hi · i)
  exact ⟨⟨⟨F,L,hL,hR⟩,hcon,hl⟩,he⟩

end Manin
