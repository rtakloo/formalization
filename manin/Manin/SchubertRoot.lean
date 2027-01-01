import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! §12, equation (roots). A Weyl word acts from the left. Its inverse
acts on the extremal weight for the right action in the paper.
The root pairing carries a contravariant map on coweights. -/

namespace Manin

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- Passing the inverse Weyl element from a weight to a coroot applies
the forward permutation on the root index. -/
theorem schubert_pairing (g : P.weylGroup) (μ : M) (i : ι) :
    P.toLinearMap (g⁻¹ • μ) (P.coroot i) =
      P.toLinearMap μ (P.coroot (P.weylGroupToPerm g i)) := by
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P (P.coroot i) (g⁻¹).val.toHom
  rw [RootPairing.Hom.coroot_coweightMap_apply] at h
  exact LinearMap.congr_fun h μ

/-- The ordered product of the reflections indexed by the entries of w. -/
noncomputable def schubertWord (w : List ι) : P.weylGroup :=
  (w.map (RootPairing.weylGroup.ofIdx P)).prod

theorem schubert_word_reverse (w : List ι) :
    schubertWord P w.reverse = (schubertWord P w)⁻¹ := by
  unfold schubertWord
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi : (RootPairing.weylGroup.ofIdx P i)⁻¹ = RootPairing.weylGroup.ofIdx P i :=
      Subtype.ext (RootPairing.Equiv.reflection_inv P i)
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,mul_inv_rev,hi,ih]

variable (w : List ι)

/-- Positions are zero-based. The prefix stops just before the chosen letter. -/
noncomputable def schubertPrefix (j : Fin w.length) : P.weylGroup :=
  schubertWord P (w.take j.val)

/-- The index of the root β at a position of the word. -/
noncomputable def schubertBeta (j : Fin w.length) : ι :=
  P.weylGroupToPerm (schubertPrefix P w j) (w.get j)

noncomputable def schubertCoefficient (μ : M) (j : Fin w.length) : R :=
  P.toLinearMap μ (P.coroot (schubertBeta P w j))

theorem schubert_beta_root (j : Fin w.length) :
    P.root (schubertBeta P w j) = schubertPrefix P w j • P.root (w.get j) :=
  (P.weylGroup_apply_root (schubertPrefix P w j) (w.get j)).symm

theorem schubert_beta_coroot (j : Fin w.length) :
    ((schubertPrefix P w j)⁻¹).val.toHom.coweightMap (P.coroot (w.get j)) =
      P.coroot (schubertBeta P w j) :=
  RootPairing.Hom.coroot_coweightMap_apply P P (w.get j) ((schubertPrefix P w j)⁻¹).val.toHom

theorem schubert_inverse_pairing (μ : M) (j : Fin w.length) :
    P.toLinearMap ((schubertPrefix P w j)⁻¹ • μ) (P.coroot (w.get j)) =
      schubertCoefficient P w μ j :=
  schubert_pairing P (schubertPrefix P w j) μ (w.get j)

theorem schubert_prefix_pairing (μ : M) (j : Fin w.length) :
    P.toLinearMap (schubertWord P (w.take j.val).reverse • μ) (P.coroot (w.get j)) =
      schubertCoefficient P w μ j := by
  rw [schubert_word_reverse]
  exact schubert_inverse_pairing P w μ j

/-- The difference between the two extremal weights at the simple
reflection has the predicted coefficient of the simple root. -/
theorem schubert_reflection_step (μ : M) (j : Fin w.length) :
    P.reflection (w.get j) ((schubertPrefix P w j)⁻¹ • μ) =
      (schubertPrefix P w j)⁻¹ • μ - schubertCoefficient P w μ j • P.root (w.get j) := by
  rw [← schubert_inverse_pairing P w μ j]
  exact P.reflection_apply _ _

end Manin
