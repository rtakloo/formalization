import Manin.EtaleCoordinates
import Manin.EtaleContinuous
import Mathlib.Topology.Algebra.MvPolynomial

/-! Lemma 6.2. The residue fiber of the affine chart has the topology
of pointwise convergence on regular functions. -/
namespace Manin
open MvPolynomial
universe v₁
variable {O A : Type v₁} [CommRing O] [CommRing A] {I : Ideal O}

structure EtalePoint (ι : Type v₁) [Algebra (MvPolynomial ι O) A] (g : A →+* O ⧸ I) where
  hom : A →+* O
  reduction : ∀ a, Ideal.Quotient.mk I (hom a) = g a
  constants : ∀ r : O, hom (algebraMap (MvPolynomial ι O) A (C r)) = r

variable {ι : Type v₁} [Algebra (MvPolynomial ι O) A] {g : A →+* O ⧸ I}

noncomputable instance [TopologicalSpace O] : TopologicalSpace (EtalePoint ι g) :=
  TopologicalSpace.induced (fun t : EtalePoint ι g => (t.hom : A → O)) inferInstance

theorem etale_point_ext {s t : EtalePoint ι g} (h : s.hom = t.hom) : s = t := by
  cases s
  cases t
  congr

theorem etale_point_eval (t : EtalePoint ι g) (P : MvPolynomial ι O) :
    t.hom (algebraMap (MvPolynomial ι O) A P) =
      eval (fun i => t.hom (algebraMap (MvPolynomial ι O) A (X i))) P := by
  have he : (t.hom.comp (algebraMap (MvPolynomial ι O) A)) =
      eval (fun i => t.hom (algebraMap (MvPolynomial ι O) A (X i))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, t.constants, eval_C]
    · intro i
      rw [RingHom.comp_apply, eval_X]
  exact DFunLike.congr_fun he P

theorem etale_point_continuous [TopologicalSpace O] (a : A) :
    Continuous (fun t : EtalePoint ι g => t.hom a) :=
  (continuous_apply a).comp (continuous_induced_dom
    (f := fun t : EtalePoint ι g => (t.hom : A → O)))

end Manin
