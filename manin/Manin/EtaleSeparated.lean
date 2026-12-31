import Manin.EtaleUnique
import Mathlib.RingTheory.AdicCompletion.Basic

/-! Lemmas 6.2 and 6.3. Fix the residue point of an affine étale
chart. Every lift of its coordinates gives exactly one local point. -/
namespace Manin
variable {R A O : Type*} [CommRing R] [CommRing A] [CommRing O] [Algebra R A]
    {I : Ideal O}

theorem unramified_fiber_injective [Algebra.FormallyUnramified R A] [IsHausdorff I O]
    {f g : A →+* O} (hI : ∀ a, f a - g a ∈ I)
    (hR : ∀ x : R, f (algebraMap R A x) = g (algebraMap R A x)) : f = g := by
  ext a
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem]
  exact formally_unramified_congr (n := n) hI
    (fun x => by rw [hR, sub_self]; exact Ideal.zero_mem _) a

end Manin
