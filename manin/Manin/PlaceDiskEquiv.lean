import Manin.PlaceEquation
import Manin.LocalDiskEquiv

/-! Lemma 6.2. The full affine fiber in the coordinates of the product
measure, with no choice of center in the normal direction. -/
namespace Manin
open IsDedekindDomain IsLocalRing MvPolynomial
open scoped NumberField

abbrev LocalPolynomial (O : Type) [CommRing O] (d : ℕ) := MvPolynomial (Option (Fin (d - 1))) O

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {d : ℕ} {A : Type} [CommRing A]
    [Algebra (LocalPolynomial (v.adicCompletionIntegers K) d) A]
    [Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers K) d) A]

set_option maxHeartbeats 800000 in
theorem place_disk_equiv (g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K))
    (hg : ∀ r : v.adicCompletionIntegers K,
      g (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (C r)) =
        residue (v.adicCompletionIntegers K) r)
    (h₀ : g (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X none)) = 0) :
    ∃ (b : Fin (d - 1) → v.adicCompletionIntegers K)
      (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers K)) d) ≃ₜ
        EtalePoint (Option (Fin (d - 1))) g),
      (∀ q, (E q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X none)) = q.val.2) ∧
      (∀ q i,
        (E q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X (some i))) = b i + q.val.1 i) := by
  obtain ⟨_,b,E,hb,hE⟩ := place_etale_coordinates v (ι := Option (Fin (d - 1))) g hg
  refine ⟨fun i => b (some i),(localResidueDiskEquiv (v.adicCompletionIntegers K) d).trans E,?_,?_⟩
  · intro q
    rw [Homeomorph.trans_apply,hE,eval_X,hb none h₀,zero_add,local_residue_disk_equiv_none]
  · intro q i
    rw [Homeomorph.trans_apply,hE,eval_X,local_residue_disk_equiv_some]

end Manin
