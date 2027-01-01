import Manin.SchubertRoot

/-! Corollary 12.1. Anderson's Bott–Samelson convention uses the
reversed list of inverses. Indices here start at zero.
See Anderson, Effective divisors on Bott–Samelson varieties, Lemma 4.2
and Appendix A, pp. 13 and 19–20 in arXiv:1501.00034. -/
namespace Manin

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

noncomputable def schubertReverseIndex (w : List ι) (j : Fin w.length) : Fin w.reverse.length :=
  ⟨w.length - 1 - j.val,by rw [List.length_reverse]; omega⟩

noncomputable def schubertGamma (v : List ι) (i : Fin v.length) : ι :=
  P.weylGroupToPerm (schubertWord P (v.drop (i.val+1)).reverse) (v.get i)

theorem schubert_gamma (w : List ι) (j : Fin w.length) :
    schubertGamma P w.reverse (schubertReverseIndex w j) = schubertBeta P w j := by
  have hi : w.reverse.length - ((schubertReverseIndex w j).val + 1) = j.val := by
    simp only [List.length_reverse,schubertReverseIndex]
    omega
  have he : w.reverse.get (schubertReverseIndex w j) = w.get j :=
    (List.getElem_eq_getElem_reverse j.isLt).symm
  unfold schubertGamma
  rw [List.reverse_drop,List.reverse_reverse,hi,he]
  rfl

/-- The two literature formulas are needed only on the chosen
character and the anticanonical class in the split boundary basis. -/
theorem schubert_anderson (w : List ι) (μ ρ : M)
    (L A : Fin w.reverse.length → R) (ℓ κ : Fin w.length → R)
    (hL : ∀ i, L i = P.toLinearMap (-(-μ)) (P.coroot (schubertGamma P w.reverse i)))
    (hA : ∀ i, A i = 1 + P.toLinearMap ρ (P.coroot (schubertGamma P w.reverse i)))
    (hℓ : ∀ j, ℓ j = L (schubertReverseIndex w j))
    (hκ : ∀ j, κ j = A (schubertReverseIndex w j)) :
    ∀ j, ℓ j = schubertCoefficient P w μ j ∧ κ j = 1 + schubertCoefficient P w ρ j := by
  intro j
  rw [hℓ,hκ,hL,hA,neg_neg,schubert_gamma]
  exact ⟨rfl,rfl⟩

end Manin
